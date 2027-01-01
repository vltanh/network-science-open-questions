module

public import CliqueSubdivisions.GrowingScaleSample

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.GrowingPivot.Bracket

open Pivot Forest Bare

namespace ScaleGrid

variable {n : ℕ} {L U z x η ξ R : ℝ}

def stations (L U η : ℝ) : Finset ℕ :=
  (range (⌊2*U/(η*L)⌋₊+1)).filter fun i => L/2 ≤ (i:ℝ)*(η*L)

structure Mesh (n : ℕ) (L U η R : ℝ) : Prop where
  count : 0 < n
  pos : 0 < L
  upper : 0 < U
  epos : 0 < η
  small : η ≤ 1/1000
  large : 1 ≤ R
  width : U ≤ R*L
  site : ∀ x, L/2 ≤ x → x ≤ 2*U → Site n x η R

lemma Mesh.station (h : Mesh n L U η R) {i : ℕ} (hi : i ∈ stations L U η) :
    Site n ((i:ℝ)*(η*L)) η R := by
  obtain ⟨hu,hl⟩ := mem_filter.mp hi
  have hp := mul_pos h.epos h.pos
  have hu' := h.upper
  apply h.site _ hl
  apply (le_div_iff₀ hp).mp
  apply le_trans _ (Nat.floor_le (show 0 ≤ 2*U/(η*L) by positivity))
  exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hu)

lemma Mesh.cover (h : Mesh n L U η R) {y : ℝ} (hl : L/2+η*L ≤ y) (hu : y ≤ 2*U) :
    ∃ i ∈ stations L U η, y-η*L ≤ (i:ℝ)*(η*L) ∧ (i:ℝ)*(η*L) ≤ y := by
  have hp := mul_pos h.epos h.pos
  have hy : 0 ≤ y := by linarith only [hl,h.pos,hp]
  let i := ⌊y/(η*L)⌋₊
  have hi : i ≤ ⌊2*U/(η*L)⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right hu hp.le)
  have hl' := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (y/(η*L)))
  have hm : y-η*L ≤ (i:ℝ)*(η*L) := by unfold i; linarith only [hl']
  exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi),by linarith only [hl,hm]⟩,
    hm,(le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hy hp.le))⟩

lemma Mesh.card (h : Mesh n L U η R) :
    ((stations L U η).card:ℝ) ≤ (1+2/η)*R := by
  have hp := mul_pos h.epos h.pos
  have hu := h.upper
  have hη := h.epos
  have hv : 2*U/(η*L) ≤ (2/η)*R := by
    rw [div_le_iff₀ hp]
    field_simp
    linarith only [h.width]
  have hcard : (stations L U η).card ≤ ⌊2*U/(η*L)⌋₊ + 1 := by
    unfold stations
    exact (card_filter_le _ _).trans (by rw [card_range])
  apply le_trans (Nat.cast_le.mpr hcard)
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [h.large,hv,Nat.floor_le (show 0 ≤ 2*U/(η*L) by positivity)]

lemma order_of_step (hn : 0 < n) {k m : ℕ} (h : stepZ n k ≤ stepZ n m) : k ≤ m := by
  have hn' : (0:ℝ) < n := by positivity
  unfold stepZ at h
  have hv : 2*(k:ℝ) / n ≤ 2*(m:ℝ) / n := by linarith only [h]
  have hu := (div_le_div_iff_of_pos_right hn').mp hv
  exact_mod_cast (show (k:ℝ) ≤ m by linarith only [hu])

lemma between {π : Ordering n} {k l m : ℕ} (hk : k ≤ m) (hl : m ≤ l)
    (h₁ : AtScale z ξ (reveal π k)) (h₂ : AtScale z ξ (reveal π l)) :
    AtScale z ξ (reveal π m) := by
  have hv : Monotone (fun j => volume (reveal π j)) := by
    intro i j hij
    unfold volume
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 (size_mono (reveal_mono π hij)))
      (surplus_mono (reveal_mono π hij))
  exact ⟨h₁.1.trans (Nat.cast_le.mpr (hv hk)), (Nat.cast_le.mpr (hv hl)).trans h₂.2.1,
    h₁.2.2.1.trans (Nat.cast_le.mpr (surplus_mono (reveal_mono π hk))),
    (Nat.cast_le.mpr (surplus_mono (reveal_mono π hl))).trans h₂.2.2.2⟩

lemma Mesh.sandwich (h : Mesh n L U η R) {π : Ordering n} (hb : 512*η ≤ ξ)
    (hs : ∀ i ∈ stations L U η, Sampled n ((i:ℝ)*(η*L)) η π) {m : ℕ}
    (hl : L ≤ stepZ n m) (hu : stepZ n m ≤ U) : AtScale (stepZ n m) ξ (reveal π m) := by
  let z := stepZ n m
  have hz : 0 < z := h.pos.trans_le hl
  have ht := mul_le_mul_of_nonneg_right h.small hz.le
  have hp := mul_le_mul_of_nonneg_left hl h.epos.le
  have hw := mul_pos h.epos hz
  obtain ⟨i,hi,hi₁,hi₂⟩ := h.cover (y := (1-2*η)*z)
    (by linarith only [hl,hp,ht,hz]) (by linarith only [hu,hw,hz])
  obtain ⟨j,hj,hj₁,hj₂⟩ := h.cover (y := (1+3*η)*z)
    (by linarith only [hl,hp,hw,hz]) (by linarith only [hu,ht,hz])
  obtain ⟨k,hk,hs₁⟩ := hs i hi
  obtain ⟨l,hl',hs₂⟩ := hs j hj
  have hi' : (i:ℝ)*(η*L) ≤ 2*z := by linarith only [hi₂,hw,hz]
  have hj' : (j:ℝ)*(η*L) ≤ 2*z := by linarith only [hj₂,ht,hz]
  have hk' : stepZ n k ≤ z := by
    linarith only [(abs_le.mp hk).2,mul_le_mul_of_nonneg_left hi' h.epos.le,hi₂]
  have hl'' : z ≤ stepZ n l := by
    linarith only [(abs_le.mp hl').1,mul_le_mul_of_nonneg_left hj' h.epos.le,hj₁,hp]
  exact between (order_of_step h.count hk') (order_of_step h.count hl'')
    (adjacent hz (by linarith only [hi₁,hp]) (by linarith only [hi₂,hw])
      h.epos h.small hb hs₁)
    (adjacent hz (by linarith only [hj₁,hp,hw]) hj₂ h.epos h.small hb hs₂)

lemma Mesh.error (h : Mesh n L U η R) (hb : 512*η ≤ ξ) :
    prob uniformOrder (fun π : Ordering n =>
      ¬ ∀ m : ℕ, L ≤ stepZ n m → stepZ n m ≤ U → AtScale (stepZ n m) ξ (reveal π m))
      ≤ ((1+2/η)*κ)/R := by
  let A (π : Ordering n) :=
    ¬ ∀ m : ℕ, L ≤ stepZ n m → stepZ n m ≤ U → AtScale (stepZ n m) ξ (reveal π m)
  let F (i : ℕ) (π : Ordering n) := ¬ Sampled n ((i:ℝ)*(η*L)) η π
  have he := prob_union (A := A) (B := fun _ => False) uniform_nonneg (stations L U η) F
    (fun π hπ _ => by
      by_contra! hh
      apply hπ
      intro m hl hu
      exact h.sandwich hb (fun i hi => not_not.mp (hh i hi)) hl hu)
  have hz : prob uniformOrder (fun _ : Ordering n => False) = 0 := by simp [prob]
  rw [hz,zero_add] at he
  have hR : 0 < R := by linarith only [h.large]
  apply le_trans he
  apply le_trans (sum_le_card_nsmul _ _ (κ/R^2) (fun i hi => (h.station hi).error))
  rw [nsmul_eq_mul]
  have := κ_pos
  apply le_trans (mul_le_mul_of_nonneg_right h.card (by positivity))
  exact le_of_eq (by field_simp)

end ScaleGrid

end CliqueSubdivisions.GrowingPivot.Bracket
