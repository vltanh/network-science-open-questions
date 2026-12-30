module

public import MayerRatios.SurfacePair

@[expose] public section

namespace MayerRatios.Surface

open Finset MeasureTheory Physical
open scoped Classical
noncomputable section

variable {m L : ℕ} {p q : Fin 3 → Fin m} {x y : Space 3}

def tile (L : ℕ) {m : ℕ} (p : Fin 3 → Fin m) :=
  shift (cube 3 L) (corner (L+1) p)

lemma interval (hx : x ∈ tile L p) (i : Fin 3) :
    (p i).val * ((L:ℝ)+1) ≤ x i ∧ x i ≤ (p i).val * ((L:ℝ)+1) + L := by
  have h₁ : 0 ≤ -((p i).val * ((L+1:ℕ):ℝ)) + x i := hx.1 i
  have h₂ : -((p i).val * ((L+1:ℕ):ℝ)) + x i ≤ L := hx.2 i
  push_cast at h₁ h₂
  exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

lemma gap (hx : x ∈ tile L p) (hy : y ∈ tile L q) (i : Fin 3) (hi : p i < q i) :
    x i + 1 ≤ y i := by
  have h : ((p i).val:ℝ) + 1 ≤ (q i).val := by
    exact_mod_cast (show (p i).val + 1 ≤ (q i).val from hi)
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ (L:ℝ)+1 by positivity)
  linarith only [hh,(interval hx i).2,(interval hy i).1]

lemma separated (hx : x ∈ tile L p) (hy : y ∈ tile L q) (hne : p ≠ q) :
    hardCore (x-y) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  rw [hardCore,ite_eq_right]
  apply not_lt.mpr
  refine le_trans ?_ (single_le_sum (f := fun j => ((x-y) j)^2) (fun _ _ => sq_nonneg _)
    (mem_univ i))
  rw [Pi.sub_apply]
  rcases lt_or_gt_of_ne hi with h|h
  · nlinarith only [gap hx hy i h]
  nlinarith only [gap hy hx i h]

lemma fits (s : Finset (Fin 3 → Fin m)) :
    (⋃ p ∈ s, tile L p) ⊆ cube 3 (m*(L+1)) := by
  intro x hx
  obtain ⟨p,_,hp⟩ := Set.mem_iUnion₂.mp hx
  constructor
  · intro i
    exact le_trans (by change 0 ≤ _; positivity) (interval hp i).1
  intro i
  change x i ≤ ((m*(L+1):ℕ):ℝ)
  push_cast
  have h : ((p i).val:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (p i).isLt
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ (L:ℝ)+1 by positivity)
  linarith only [hh,(interval hp i).2]

lemma tiled (L : ℕ) (s : Finset (Fin 3 → Fin m)) (t : ℝ) :
    s.card * logPartition hardCore (cube 3 L) t ≤
      logPartition hardCore (⋃ p ∈ s, tile L p) t := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty,card_empty,
      Nat.cast_zero,zero_mul]
    exact (log_bounds sphereRepulsive MeasurableSet.empty (by simp) t).1
  | @insert p s hp ih =>
    obtain ⟨hs,hw,_⟩ := copies sphereRepulsive (domainUnion sphereRepulsive)
      (D := cube 3 L) measurableSet_Icc (Box.cubeFinite _ _) t s (corner (L+1))
    have he : MeasurableSet (tile L p) :=
      measurableSet_Icc.preimage (measurable_const.add measurable_id)
    have hv : volume (tile L p) ≠ ⊤ := by
      rw [tile,shift,measure_preimage_add]
      exact Box.cubeFinite _ _
    have hX : ∀ x ∈ tile L p, ∀ y ∈ ⋃ q ∈ s, tile L q, hardCore (x-y) = 0 := by
      intro x hx y hy
      obtain ⟨q,hq,h⟩ := Set.mem_iUnion₂.mp hy
      exact separated hx h (fun e => hp (e.symm ▸ hq))
    have hd : Disjoint (tile L p) (⋃ q ∈ s, tile L q) := by
      refine Set.disjoint_left.mpr fun _ hx hy => ?_
      have h := hX _ hx _ hy
      simp [hardCore] at h
    rw [Finset.set_biUnion_insert,
      add_log sphereRepulsive (E := ⋃ q ∈ s, tile L q) he hs hv hw hd hX t,
      card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact add_le_add (shifted hardCore (cube 3 L) (corner (L+1) p) t).symm.le ih

/-- The integer grid leaves a unit gap after each free cube. -/
lemma finite_bound (L m : ℕ) (hL : 0 < L) (hm : 0 < m) (t : ℝ) :
    boxPressure hardCore L t ≤ (1 + 1 / (L:ℝ))^3 * boxPressure hardCore (m*(L+1)) t := by
  let s := (univ : Finset (Fin 3 → Fin m))
  obtain ⟨hs,hw,_⟩ := copies sphereRepulsive (domainUnion sphereRepulsive)
    (D := cube 3 L) measurableSet_Icc (Box.cubeFinite _ _) t s (corner (L+1))
  have hh := (tiled L s t).trans
    (log_mono sphereRepulsive (E := cube 3 (m*(L+1))) hs measurableSet_Icc hw
      (Box.cubeFinite _ _) (fits s) t)
  rw [show s = univ from rfl,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_pow] at hh
  have h := div_le_div_of_nonneg_right hh (show 0 ≤ (m:ℝ)^3 * (L:ℝ)^3 by positivity)
  unfold boxPressure
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  convert h using 1
  · field_simp
  field_simp

end
end MayerRatios.Surface
