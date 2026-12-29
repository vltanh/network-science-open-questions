module

public import FiberBound.Prices
public import FiberBound.Universal

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Layer

open Incidence
open scoped BigOperators

variable {Q : Type}

variable {I : Type} [Fintype I] [Nonempty I] [Fintype Q]

lemma total_pos (L : I → Finset Q) (J : Finset Q) (hL : allLabels L J) :
    0 < total L J := by
  refine sum_pos (fun i _ => ?_) univ_nonempty
  have h : 0 < size L J i := by
    unfold size
    exact_mod_cast card_pos.mpr (eligible_nonempty (hL.1 i))
  positivity

lemma parameter (h t z δ : ℝ) (hh : 0 < h) (ht : 0 < t) (hδ : 0 < δ) (n : ℕ) :
    ∃ m : ℕ, 1 < m ∧ h * n < ((m:ℝ)-1)*t ∧ z < ((m:ℝ)-1)*δ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (h*n/t) (z/δ)+1)
  have h₁ : h*n/t < m-1 := by linarith [le_max_left (h*n/t) (z/δ)]
  have h₂ : z/δ < m-1 := by linarith [le_max_right (h*n/t) (z/δ)]
  have h₀ : 1 < (m:ℝ) := by linarith [show 0 ≤ h*n/t by positivity]
  exact ⟨m,by exact_mod_cast h₀,(div_lt_iff₀ ht).mp h₁,(div_lt_iff₀ hδ).mp h₂⟩

/-- Finite selector estimates yield Cayley graphs with the prescribed normalized bounds. -/
lemma realize (L : I → Finset Q) (J : Finset Q) (hj : J.Nonempty) (hL : allLabels L J)
    (ρ : Equiv.Perm Q →* Equiv.Perm I) (hr : ∀ a i, L (ρ a i) = chosen (L i) a)
    (x w : ℝ) (hx : weight L J (fun i => (L i).card) = total L J * (J.card:ℝ) * x)
    (hw : mixing L J w) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
      (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ n < S.card ∧
      IsLUB (finiteScores R) a ∧ IsLUB (lawScores R e) b ∧ 0 < a ∧
      a ≤ S.card ∧ S.card * a / (2*S.card-a) ≤ b ∧ x ≤ a/S.card ∧ b/S.card < w+δ := by
  let h : ℝ := Fintype.card (Equiv.Perm Q)
  let z : ℝ := 2*Fintype.card (I × I)
  have hh : 0 < h := by unfold h; exact_mod_cast Fintype.card_pos
  have ht := total_pos L J hL
  obtain ⟨m,hm,hn,hz⟩ := parameter h _ z _ hh ht hδ n
  let : NeZero m := ⟨by omega⟩
  let M := Multiplicative (ZMod m)
  have hM : Fintype.card M = m := by simp [M,ZMod.card]
  obtain ⟨G,g,e,S,he,hs⟩ := model L ρ hr (M := M) (by omega) J hL
  let : Countable (Atlas L M) := atlas_countable L
  have hd := regular L he
  rw [hM] at hd
  change h * S.card = _ at hd
  have hn' : n < S.card := by
    have h' : (n:ℝ) < S.card := lt_of_mul_lt_mul_left (hn.trans_eq hd.symm) hh.le
    exact_mod_cast h'
  have hs' : S.Nonempty := card_pos.mp (by omega)
  have hd' : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs'
  obtain ⟨a,b,ha,hb,ha0,had,_,hprof,_⟩ := universal _ _ S he hs'
  refine ⟨_,_,inferInstance,_,_,e,S,a,b,he,hn',ha,hb,ha0,had,hprof,?_,?_⟩
  · have hr' : 0 < (J.card:ℝ) := by exact_mod_cast card_pos.mpr hj
    have ha' := star_bound L J hj a ha.1
    rw [hM,hx] at ha'
    change _ ≤ h * J.card * a at ha'
    rw [le_div_iff₀ hd']
    apply le_of_mul_le_mul_left _ (mul_pos hh hr')
    rw [← mul_assoc, ← mul_assoc,← hd] at ha'
    linarith
  · have hb' := hb.2 (law_bound L J hL hw he hs)
    rw [hM] at hb'
    change b ≤ ((m-1:ℝ) * (total L J * w) + z * total L J) / h at hb'
    rw [le_div_iff₀ hh, ← mul_assoc,← hd] at hb'
    rw [div_lt_iff₀ hd']
    apply lt_of_mul_lt_mul_left _ hh.le
    have hz' := mul_lt_mul_of_pos_right hz ht
    rw [mul_right_comm _ δ,← hd] at hz'
    linarith

end Layer

end FiberBound
