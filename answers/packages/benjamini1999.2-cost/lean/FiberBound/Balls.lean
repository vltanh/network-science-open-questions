module

public import FiberBound.Edges

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

variable {H : Type} [Fintype H]

def core (H : Type) [Fintype H] (n : ℕ) := ball (1 : Base H) n

@[simp] lemma mem_core {n : ℕ} {x : Base H} : x ∈ core H n ↔ depth x ≤ n := mem_ball

lemma old_count (H : Type) [Fintype H] (n : ℕ) :
    ∑ x ∈ core H (n+1), (if x ∈ core H n then (1:ℝ) else 0) = (core H n).card := by
  rw [sum_boole]
  congr 2
  ext x
  simp
  omega

lemma root_count (H : Type) [Fintype H] (n : ℕ) (a : ℝ) :
    ∑ x ∈ core H n, (if x = 1 then a else 0) = a := by
  rw [sum_ite_eq' _ _ (fun _ => a)]
  simp

lemma ball_card (H : Type) [Fintype H] (k : ℕ) (hH : Fintype.card H = k+1) (n : ℕ) :
    ((core H (n+1)).card : ℝ) = k * ((core H n).card : ℝ) + 2 := by
  let A := core H (n+1)
  have hleft : ∀ x ∈ A,
      (∑ i : H, if step i*x ∈ A ∧ up x = some i then (1:ℝ) else 0) =
      1 - if x = 1 then 1 else 0 := by
    intro x hx
    cases hu : up x with
    | none => simp [up_none.mp hu]
    | some j =>
      have hne : x ≠ 1 := by rintro rfl; simp at hu
      have hj : step j*x ∈ A := mem_core.mpr
        ((parent hu).2.symm ▸ (mem_core.mp hx) |>.trans' (by omega))
      rw [sum_eq_single j]
      · simp [hne,hj]
      · intro i _ hi; simp [Ne.symm hi]
      · simp
  have hright : ∀ x ∈ A,
      (∑ i : H, if step i*x ∈ A ∧ up x ≠ some i then (1:ℝ) else 0) =
      k * (if x ∈ core H n then 1 else 0) + if x = 1 then 1 else 0 := by
    intro x _
    have hiff (i : H) :
        (step i*x ∈ A ∧ up x ≠ some i) ↔ x ∈ core H n ∧ up x ≠ some i := by
      by_cases hu : up x = some i
      · simp [hu]
      · simp [A,hu,(child hu).2]
    simp_rw [hiff]
    cases hu : up x with
    | none => simp [up_none.mp hu, hH]
    | some j =>
      have hne : x ≠ 1 := by rintro rfl; simp at hu
      by_cases hx : x ∈ core H n
      · have hs : univ.filter (fun i : H => j ≠ i) = univ.erase j := by
          ext i
          simp [ne_comm]
        simp only [hx, Option.some.injEq, ne_eq, true_and, ite_true, ite_eq_right hne,
          mul_one, add_zero]
        rw [sum_boole]
        simp [← ne_eq, hs,card_erase_of_mem (mem_univ j), hH]
      · simp [hx,hne]
  have he := (sum_congr rfl hleft).symm.trans
    ((reverse_sum A (fun _ _ => (1:ℝ))).trans (sum_congr rfl hright))
  unfold A at he
  rw [sum_add_distrib, ← mul_sum, old_count, root_count, sum_sub_distrib,
    root_count, sum_const, nsmul_eq_mul] at he
  linarith

lemma ball_grows (H : Type) [Fintype H] (k : ℕ) (hk : 2 ≤ k)
    (hH : Fintype.card H = k+1) :
    Filter.Tendsto (fun n => (core H n).card) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_mono _ Filter.tendsto_id
  intro n
  change n ≤ (core H n).card
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have he := ball_card H k hH n
    have hc : (core H (n+1)).card = k*(core H n).card+2 := by exact_mod_cast he
    rw [hc]
    have hm := Nat.mul_le_mul_right (core H n).card hk
    omega

/-- The ball is filled except for the label of each leaf's incoming edge. -/
def filled (H : Type) [Fintype H] (n : ℕ) : Finset (Vertex H) :=
  ((core H (n+1)) ×ˢ (univ : Finset H)).filter
    (fun v => v.1 ∈ core H n ∨ up v.1 ≠ some v.2)

lemma filled_inside {x : Base H} {n : ℕ} (h : x ∈ core H n) :
    slice (filled H n) x = univ := by
  have hl : x ∈ core H (n+1) := mem_core.mpr (Nat.le_succ_of_le (mem_core.mp h))
  ext a
  simp only [mem_slice, filled, mem_filter, mem_product, hl, h, mem_univ, true_or, and_self]

lemma filled_outer {x : Base H} {n : ℕ} {j : H} (h : x ∈ core H (n+1))
    (hu : up x = some j) :
    (slice (filled H n) x).erase j = univ.erase j := by
  ext a
  simp only [mem_erase, mem_slice, filled, mem_filter, mem_product, h, hu, mem_univ,
    true_and, ne_eq, Option.some.injEq, and_true]
  tauto

lemma filled_size (k : ℕ) (hH : Fintype.card H = k+1)
    {n : ℕ} {x : Base H} (h : x ∈ core H (n+1)) :
    size (filled H n) x = k + if x ∈ core H n then 1 else 0 := by
  by_cases hi : x ∈ core H n
  · rw [size,filled_inside hi,card_univ,hH,ite_eq_left hi]
  · cases hu : up x with
    | none => simp [up_none.mp hu] at hi
    | some j =>
      have he : slice (filled H n) x = univ.erase j := by
        have e := filled_outer h hu
        rwa [erase_eq_of_notMem (by simp only [mem_slice,filled,mem_filter,hi,hu]; simp)] at e
      rw [size,he, card_erase_of_mem (mem_univ _),card_univ,hH,ite_eq_right hi]
      omega

lemma filled_support (H : Type) [Fintype H] (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1)
    (n : ℕ) : support (filled H n) = core H (n+1) := by
  ext x
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact (mem_product.mp (mem_filter.mp hv).1).1
  · intro h
    rw [mem_support, filled_size k hH h]
    omega

lemma filled_card (H : Type) [Fintype H] (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1)
    (n : ℕ) : ((filled H n).card : ℝ) = ((k:ℝ)^2+1)*(core H n).card+2*k := by
  rw [card_slices,filled_support H k hk hH, Nat.cast_sum]
  have hs : ∀ x ∈ core H (n+1), (size (filled H n) x : ℝ) =
      (k:ℝ) + if x ∈ core H n then 1 else 0 := by
    intro x hx
    rw [filled_size k hH hx]
    push_cast; simp
  rw [sum_congr rfl hs, sum_add_distrib,old_count,sum_const,nsmul_eq_mul,ball_card H k hH]
  ring

lemma filled_edges (H : Type) [Fintype H] (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1)
    (n : ℕ) : (∑ v ∈ filled H n, inside (filled H n) v) =
      2*((k:ℝ)^2*(k*(core H n).card+1)) := by
  let K := filled H n
  have hs : ∀ x ∈ core H (n+1), (pin K x : ℝ) * cin K x =
      (k:ℝ)^2 - if x = 1 then (k:ℝ)^2 else 0 := by
    intro x hx
    cases hu : up x with
    | none => simp [cin,up_none.mp hu]
    | some j =>
      have hne : x ≠ 1 := by rintro rfl; simp at hu
      have hi : step j*x ∈ core H n := by
        rw [mem_core, (parent hu).2] at hx
        exact mem_core.mpr (Nat.le_of_succ_le_succ hx)
      simp [pin,cin,hu,width,K,filled_inside hi,filled_outer hx hu,
        card_erase_of_mem (mem_univ j),hH,hne,sq]
  rw [edge_count,filled_support H k hk hH,sum_congr rfl hs,sum_sub_distrib,root_count,
    sum_const,nsmul_eq_mul,ball_card H k hH]
  ring

/-- Proposition 15 `prop:finiteThreshold`.
Fully branched balls with partial leaf fibers give the finite supremum. -/
theorem finiteThreshold (H : Type) [Fintype H]
    (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1) :
    IsLUB (finiteMeans H) (2 * single k) := by
  refine ⟨fun d hd => (finiteUpper H k hk hH d hd).le, ?_⟩
  intro y hy
  have ht := ((singleBall k (by exact_mod_cast hk)).comp (ball_grows H k hk hH)).const_mul 2
  apply le_of_tendsto ht
  refine Filter.Eventually.of_forall fun n => hy ?_
  have hne : (filled H n).Nonempty := by
    have h : (1 : Base H) ∈ core H (n+1) := ball_zero _ _
    rw [← filled_support H k hk hH] at h
    obtain ⟨x,hx,_⟩ := mem_image.mp h
    exact ⟨x,hx⟩
  refine ⟨filled H n,hne,?_⟩
  change _ = (∑ v ∈ filled H n, inside (filled H n) v) / (filled H n).card
  rw [filled_edges H k hk hH, filled_card H k hk hH, mul_div_assoc]
  rfl

end FiberBound
