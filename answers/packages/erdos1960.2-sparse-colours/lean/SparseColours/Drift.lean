module

public import SparseColours.Local

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

namespace Frame

variable (p : Frame V)
variable {ε : ℝ}

def reserve (r i : ℕ) (u : V) (ε : ℝ) : Graph V → ℝ :=
  slice (incident u) i fun x => p.off r u x * (top ε - p.potential r u ε x)

def arrival (r i : ℕ) (u : V) (x : Graph V) : ℝ :=
  if degree (incident u) x + 1 = i then p.paid r (rest (incident u) x) else 0

lemma reserve_nn (r i : ℕ) (u : V) (he : 0 < ε) (x : Graph V) :
    0 ≤ p.reserve r i u ε x :=
  slice_nn _ _ (fun _ => mul_nonneg (p.off_nn _ _ _) (sub_nonneg.mpr
    (p.potential_le r u he _))) x

lemma reserve_zero (r i : ℕ) (u : V) (he : 0 < ε) :
    p.reserve r i u ε 0 ≤ top ε * term p.A i * p.W 0 := by
  by_cases hi : i = 0
  · subst i
    have hh := mul_le_mul (p.D_zero r) (sub_le_self (top ε) (p.potential_nn r u he 0))
      (sub_nonneg.mpr (p.potential_le r u he 0)) p.h0
    simpa [reserve,slice,degree,removed,rest,off,term,mul_comm (p.W 0)] using hh
  · simpa [reserve,slice,degree,removed,Ne.symm hi] using
      mul_nonneg (mul_nonneg (top_nn he) (term_nn p.apos.le i)) p.h0

lemma reserve_left (r : ℕ) (u : V) (he : 0 < ε) (x : Graph V) :
    p.off r u x * (top ε - p.potential r u ε x) ≤
      top ε * p.paid r (rest (incident u) x) := by
  unfold paid
  split
  · rw [mul_comm (top ε)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (p.potential_nn r u he x))
      (p.off_nn r u x)
  · rename_i h
    have h' := (lt_of_not_ge h).trans_le (opt_mono p.q (rest_le _ _))
    simp [p.potential_eq u he h']

lemma reserve_off (r : ℕ) (u : V) (he : 0 < ε) (x : Graph V) (e : Pair V)
    (hi : incident u e ≠ true) :
    p.off r u (e ::ₘ x) * (top ε - p.potential r u ε (e ::ₘ x)) ≤
    p.off r u x * (top ε - p.potential r u ε (e ::ₘ x)) +
      top ε * p.inc r (rest (incident u) x) e := by
  by_cases h : opt p.q (e ::ₘ rest (incident u) x) ≤ r
  · have hm := sub_nonneg.mpr (p.mono r (Multiset.le_cons_self (rest (incident u) x) e))
    rw [inc,ite_eq_left h,off,off,(absent_step _ hi x).2.1]
    linarith only [mul_nonneg hm (p.potential_nn r u he (e ::ₘ x))]
  · have hh : r < opt p.q (e ::ₘ x) := (lt_of_not_ge h).trans_le (opt_mono p.q
      (Multiset.cons_le_cons _ (rest_le (incident u) x)))
    simp [p.potential_eq u he hh,inc,h]

lemma reserve_step (r i : ℕ) (u : V) (he : 0 < ε) (x : Graph V) (e : Pair V) :
    slice (incident u) i (fun y => p.off r u y * p.gap r u ε y e) x +
    p.reserve r i u ε (e ::ₘ x) ≤ p.reserve r i u ε x +
    top ε * (slice (incident u) i (fun y => p.inc r (rest (incident u) y) e) x +
      flag (incident u) e * p.arrival r i u x) := by
  by_cases h : incident u e = true
  · have hd := incident_step _ h x
    have h₁ := p.reserve_left r u he (e ::ₘ x)
    rw [hd.2.1] at h₁
    simp only [reserve,arrival,slice,hd.1,flag,h,ite_true,one_mul]
    by_cases hx : degree (incident u) x = i
    · have hx' : degree (incident u) x + 1 ≠ i := by omega
      simp only [ite_eq_left hx,ite_eq_right hx',add_zero,gap]
      linarith only [mul_nonneg (p.off_nn r u x) (sub_nonneg.mpr
        (p.potential_le r u he (e ::ₘ x))),mul_nonneg (top_nn he)
          (p.inc_nn r (rest (incident u) x) e)]
    · simp only [ite_eq_right hx,zero_add]
      split
      · exact h₁
      · simp
  · simp only [reserve,slice,(absent_step _ h x).1,flag,ite_eq_right h,zero_mul,add_zero]
    split
    · unfold gap
      linarith only [p.reserve_off r u he x e h]
    · simp


lemma reserve_average (r i : ℕ) (u : V) (he : 0 < ε) (x : Graph V) :
    slice (incident u) i (p.growth r u ε) x +
      ((avg fun e => p.reserve r i u ε (e ::ₘ x)) - p.reserve r i u ε x)
    ≤ top ε * (slice (incident u) i (fun y => avg (p.inc r (rest (incident u) y))) x +
      (2 / Fintype.card V) * p.arrival r i u x) := by
  let _ := pair_nonempty p.hn
  rw [← add_sub_assoc,sub_le_iff_le_add',← incident_rate p.hn]
  have hh := avg_le (p.reserve_step r i u he x)
  by_cases hd : degree (incident u) x = i <;>
    simpa only [slice,hd,ite_true,ite_false,avg_add,mul_avg,avg_mul,avg_const,
      growth,drift,rate] using hh

lemma slices_off (L i : ℕ) (hL : L ≤ p.L) (u : V) {f : Graph V → ℝ} (hf : ∀ x, 0 ≤ f x) :
    mass L (slice (incident u) i (fun y => f (rest (incident u) y))) ≤
      term p.A i * mass L f := by
  refine (slices_rest _ _ _ hf).trans (mul_le_mul_of_nonneg_right
    (term_mono (mul_nonneg (by positivity) (rate_nn _)) ?_ _) (mass_nonneg L hf))
  rw [incident_rate p.hn]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (by positivity)).trans p.hL

lemma arrival_mass (r i : ℕ) (u : V) :
    (2 / Fintype.card V : ℝ) * mass (p.L-1) (p.arrival r i u) ≤
      i * term p.A i * p.Q := by
  cases i with
  | zero =>
    have h : p.arrival r 0 u = fun _ => 0 := by ext; simp [arrival]
    simp [h,mass_zero]
  | succ i =>
    have he : p.arrival r (i+1) u =
        slice (incident u) i (fun y => p.paid r (rest (incident u) y)) := by
      ext
      simp [arrival,slice]
    rw [he,Nat.cast_succ,term_step]
    refine (mul_le_mul_of_nonneg_left (p.slices_off (p.L-1) i (by omega) u (p.paid_nn r))
      (by positivity)).trans ?_
    have hh := (mass_mono (p.paid_nn r) (Nat.sub_le p.L 1)).trans (p.base_bound r)
    calc
      _ ≤ (2 / Fintype.card V : ℝ) * (term p.A i * (p.L * p.Q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (term_nn p.apos.le i))
          (by positivity)
      _ = (p.L * (2 / Fintype.card V : ℝ)) * term p.A i * p.Q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p.hL
        (term_nn p.apos.le i)) p.Q_nn

lemma growth_mass (r i : ℕ) (u : V) (he : 0 < ε) :
    mass (p.L-1) (slice (incident u) i (p.growth r u ε)) ≤
      ((i:ℝ)+1) * term p.A i * top ε * p.Q := by
  have h := mass_le (p.L-1) (p.reserve_average r i u he)
  rw [mass_add,telescope,mass_mul,mass_add,mass_mul] at h
  have hi := (p.slices_off (p.L-1) i (by omega) u
    (fun x => avg_nonneg (p.inc_nn r x))).trans (mul_le_mul_of_nonneg_left
      (p.inc_step r) (term_nn p.apos.le i))
  have hh := h.trans (mul_le_mul_of_nonneg_left (add_le_add hi (p.arrival_mass r i u))
    (top_nn he))
  have hq : p.variation = p.Q - p.W 0 := by rw [Q]; ring
  rw [hq] at hh
  linarith only [hh,p.reserve_zero r i u he,
    draws_nonneg (p.reserve_nn r i u he) (p.L-1) 0]

end Frame

end SparseColours.Occ
