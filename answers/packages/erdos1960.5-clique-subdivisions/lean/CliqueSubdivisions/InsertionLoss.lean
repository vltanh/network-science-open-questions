module

public import CliqueSubdivisions.InsertionSeeds

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions

namespace Insertion

variable {n L : ℕ} {p q : ℝ} {W T A B : Finset (Fin n)} {C : Fin n → Fin n → Prop}

def extra (T X A : Finset (Fin n)) : Prop :=
  T ⊆ A ∧ ∃ x ∈ X, x ∈ A ∧ x ∉ T

def collision (T : Finset (Fin n)) (C : Fin n → Fin n → Prop) (A : Finset (Fin n)) : Prop :=
  ∃ x ∉ T, extra (insert x T) (univ.filter (C x)) A

lemma extra_bound (h : Rates p q) (T X : Finset (Fin n)) :
    prob (incidentWeight p q) (extra T X) ≤ X.card * p ^ (T.card+1) := by
  let J (x : Fin n) (A : Finset (Fin n)) := x ∉ T ∧ insert x T ⊆ A
  refine union_bound h.nonneg X J _ ?_ ?_
  · rintro A ⟨ht,x,hx,ha,hn⟩
    exact ⟨x,hx,hn,insert_subset ha ht⟩
  intro x _
  by_cases hx : x ∈ T
  · have h₀ : prob (incidentWeight p q) (J x) = 0 := by simp [prob, J, hx]
    rw [h₀]
    exact pow_nonneg h.lo _
  refine (prob_mono h.nonneg (B := fun A => insert x T ⊆ A) fun _ hj => hj.2).trans ?_
  rw [← card_insert_of_notMem hx]
  exact h.forced_le _

lemma collision_bound (h : Rates p q) (T : Finset (Fin n))
    (hcap : ∀ x, (univ.filter (C x)).card ≤ L) :
    prob (incidentWeight p q) (collision T C) ≤ (n:ℝ) * (L * p ^ (T.card+2)) := by
  let J (x : Fin n) (A : Finset (Fin n)) := x ∉ T ∧ extra (insert x T) (univ.filter (C x)) A
  conv_rhs => lhs; rw [← Fintype.card_fin n, ← card_univ]
  refine union_bound h.nonneg univ J _ ?_ ?_
  · rintro A ⟨x,hx,he⟩
    exact ⟨x,mem_univ _,hx,he⟩
  intro x _
  by_cases hx : x ∈ T
  · have h₀ : prob (incidentWeight p q) (J x) = 0 := by simp [prob, J, hx]
    rw [h₀]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h.lo _)
  refine (prob_mono h.nonneg (B := extra (insert x T) (univ.filter (C x)))
    fun _ hj => hj.2).trans ((extra_bound h _ _).trans ?_)
  rw [card_insert_of_notMem hx]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcap x)) (pow_nonneg h.lo _)

lemma extends_clean (hw : T ⊆ W) (hc : clean B C T) (hsym : ∀ x y, C x y → C y x)
    (ha : T ⊆ A) (he : ¬ extra T (W ∪ forbidden B C T) A)
    (hp : ¬ collision T C A) :
    A ∩ W = T ∧ clean B C A := by
  have no (x : Fin n) (hx : x ∈ A) (hf : x ∈ W ∪ forbidden B C T) : x ∈ T := by
    by_contra hn
    exact he ⟨ha,x,hf,hx,hn⟩
  have hx (x y : Fin n) (xt : x ∈ T) (ya : y ∈ A) (hxy : C x y) : y ∈ T :=
    no y ya (mem_union_right _ (mem_union_right _ (mem_biUnion.mpr
      ⟨x,xt,mem_filter.mpr ⟨mem_univ _,hxy⟩⟩)))
  refine ⟨Subset.antisymm ?_ (subset_inter ha hw), disjoint_left.mpr ?_, ?_⟩
  · intro x h
    obtain ⟨xa,xw⟩ := mem_inter.mp h
    exact no x xa (mem_union_left _ xw)
  · intro x xa xb
    exact disjoint_left.mp hc.1 (no x xa (mem_union_right _ (mem_union_left _ xb))) xb
  intro x xa y ya hxy hC
  by_cases xt : x ∈ T
  · exact hc.2 xt (hx x y xt ya hC) hxy hC
  have yt : y ∉ T := fun hy => xt (hx y x hy xa (hsym x y hC))
  exact hp ⟨x,xt,insert_subset xa ha,y,mem_filter.mpr ⟨mem_univ _,hC⟩,ya,
    fun hy => yt ((mem_insert.mp hy).resolve_left hxy.symm)⟩

def loss (n D W B L : ℕ) (p q : ℝ) : ℝ :=
  n * (q-p) + (W + B + (D:ℝ) * L) * p + n * (L:ℝ) * p^2

lemma clean_lower (h : Rates p q) (hw : T ⊆ W) (hc : clean B C T)
    (hsym : ∀ x y, C x y → C y x) (hcap : ∀ x, (univ.filter (C x)).card ≤ L) :
    p^T.card * (1 - loss n T.card W.card B.card L p q) ≤
      prob (incidentWeight p q) (fun A => A ∩ W = T ∧ clean B C A) := by
  let X := W ∪ forbidden B C T
  let Q (A : Finset (Fin n)) := T ⊆ A ∧ ¬ extra T X A
  have h₁ : prob (incidentWeight p q) (fun A => T ⊆ A) ≤
      prob (incidentWeight p q) Q + prob (incidentWeight p q) (extra T X) :=
    prob_add h.nonneg (fun A ht hn => by_contra fun he => hn ⟨ht,he⟩)
  have h₂ : prob (incidentWeight p q) Q ≤
      prob (incidentWeight p q) (fun A => A ∩ W = T ∧ clean B C A) +
        prob (incidentWeight p q) (collision T C) :=
    prob_add h.nonneg (fun A ht hn =>
      by_contra fun hp => hn (extends_clean hw hc hsym ht.1 ht.2 hp))
  have h₃ : (X.card:ℝ) ≤ (W.card:ℝ) + B.card + (T.card:ℝ) * L := by
    rw [add_assoc]
    exact_mod_cast (card_union_le W (forbidden B C T)).trans
      (Nat.add_le_add_left (forbidden_size B T hcap) _)
  have he := (extra_bound h T X).trans
    (mul_le_mul_of_nonneg_right h₃ (pow_nonneg h.lo _))
  have hp := collision_bound h T hcap
  rw [pow_succ] at he
  rw [pow_add] at hp
  unfold loss
  linarith only [h.forced_ge T, h₁, h₂, he, hp]

end Insertion

end CliqueSubdivisions
