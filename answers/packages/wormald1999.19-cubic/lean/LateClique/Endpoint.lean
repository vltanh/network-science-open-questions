module

public import LateClique.Isolation
public import LateClique.SmallProcess

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Sum

variable {k m d i I j t : ℕ} {G : Graph (Fin k)} {J : Graph (Fin m)}
  {x y : Fin k} {v w : Fin m}

variable {z : ℝ} {E : Graph (Fin k ⊕ Fin m) → Prop}

variable {M : ℕ}

def payoff (d i : ℕ) (E : Graph (Fin k ⊕ Fin m) → Prop) (J : Graph (Fin m)) : ℝ :=
  remaining d E (i+d*k/2) emptyGraph J

def endCost (d i : ℕ) (E : Graph (Fin k ⊕ Fin m) → Prop) (a : ℝ) : Prop :=
  ∀ J : Graph (Fin m), ExactStage d i J → ready d J → payoff d i E J = a

lemma split_active (d k : ℕ) (J : Graph (Fin m)) :
    active d (leftSide k m)ᶜ (splitGraph emptyGraph J) =
      (active d univ J).image inr := by
  ext z
  cases z <;> simp

lemma split_deficit (d k : ℕ) (J : Graph (Fin m)) :
    deficit d univ (splitGraph (emptyGraph : Graph (Fin k)) J) =
      d*k + deficit d univ J := by
  rw [deficit,Fintype.sum_sum_type]
  simp [deficit,mul_comm]

lemma tiny_sides (d k m : ℕ) : onSides (smallFinish d (leftSide k m)) := fun _ h => h.1

lemma realize_sides (d m : ℕ) (E : EdgeSet k) :
    onSides (m:=m) (realizes d E) := by
  intro G h
  rintro (x|v) hx (y|w) hy
  · simp at hy
  · exact h.2.1 x w
  · simp at hx
  simp at hx

lemma endpoint_tiny (hk : 1 ≤ k) (hd : k ≤ d) (m i : ℕ) :
    endCost d i (smallFinish d (leftSide k m)) (smallProb k i) := by
  intro J s h
  let G := splitGraph (emptyGraph : Graph (Fin k)) J
  have hg : SmallState d (leftSide k m) G := by
    refine ⟨split_valid (empty_valid _ _) s.valid,?_,?_,?_⟩
    · rintro (x|v) hx (y|w) hy <;> simp_all [G,splitGraph]
    · rintro (x|v) hx
      · simp at hx
      simp [G] at hx
      have hh := h.1 v
      simp [G]
      omega
    rintro (x|v) hx (y|w) hy
    · simp at hx
    · simp at hx
    · simp at hy
    simp [G] at hx hy
    exact h.2 v (by simp [hx]) w (by simp [hy])
  have ha : #(active d (leftSide k m)ᶜ G) = 2*i := by
    unfold G
    rw [split_active,card_image_of_injective _ inr_injective,active_singles h.1,s.index]
  have ht : deficit d univ G / 2 ≤ i+d*k/2 := by
    unfold G
    rw [split_deficit,s.index]
    omega
  exact (smallProcess (j:=i) _ (left_card _ _) hk hd G hg (by convert! ha using 1; congr!) ht).1

lemma endpoint_target (hd : 1 ≤ d) (E : EdgeSet k) (he : Target d E) (m i : ℕ) :
    endCost d i (realizes (m:=m) d E) (tailProb E E i) := by
  intro J s h
  let G := splitGraph (emptyGraph : Graph (Fin k)) J
  have hg : LastState d E E (active d univ J) G := by
    refine ⟨split_valid (empty_valid _ _) s.valid,?_,?_,?_,?_⟩
    · intro x y hxy
      simp [G,splitGraph,emptyGraph]
    · intro x y
      exact id
    · intro y
      have hh := h.1 y
      have hb := s.valid.bound y
      simp [G]
      split <;> omega
    exact fun x hx y hy => h.2 x hx y hy
  have ha := (active_singles h.1).trans s.index
  have hsize : i+d*k/2 = #E+i := by rw [Nat.mul_comm d k,← he.size hd]; omega
  rw [payoff,remaining,hsize]
  exact tailProcess _ _ he (Subset.refl _) _ ha G hg

end LateClique
