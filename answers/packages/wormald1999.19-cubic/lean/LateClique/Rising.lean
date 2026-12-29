module

public import LateClique.TailRecurrence

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {k d r e j J : ℕ} {E U : EdgeSet k} {p : Fin k × Fin k}


def pairPoly (x : ℝ) := x*(x-1)/2

lemma pairPoly_two (j : ℕ) : pairPoly (2*(j:ℝ)) = outsidePairs j := by
  unfold pairPoly outsidePairs
  ring

lemma pairPoly_le {x D r : ℝ} (hx : 2 ≤ x) (hr : 0 ≤ r) (hd : r ≤ D) :
    pairPoly (x+D+r) * pairPoly x ≤ pairPoly (x+D) * (pairPoly x + r*x) := by
  have h1 : 0 ≤ D := hr.trans hd
  have h : 0 ≤ 2 * D * (x+D) - (r-1)*(x-1) := by
    nlinarith [mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ x-1)]
  have h2 : 0 ≤ r*x*(2*D*(x+D)-(r-1)*(x-1)) :=
    mul_nonneg (mul_nonneg hr (by linarith)) h
  unfold pairPoly
  linarith

lemma rising_pos (D j r : ℕ) : 0 < rising D j r :=
  prod_pos fun _ _ => by positivity

lemma rising_step (D j r : ℕ) :
    rising D j (r+1) = rising D j r * (2*(j:ℝ)+D+r+1) := by
  unfold rising
  exact prod_range_succ _ _

lemma rising_pair (D r : ℕ) (hj : 1 ≤ j) :
    rising D j r * pairPoly (2*(j:ℝ)+D) =
      rising D (j-1) r * pairPoly (2*(j:ℝ)+D+r) := by
  induction r with
  | zero => simp [rising]
  | succ r ih =>
    rw [rising_step,rising_step D (j-1),mul_right_comm,ih]
    push_cast
    rw [Nat.cast_sub hj]
    unfold pairPoly
    push_cast
    ring

lemma rising_order {D H : ℕ} (h : D ≤ H) (j r : ℕ) :
    rising D j r ≤ rising H j r := by
  induction r with
  | zero => simp [rising]
  | succ r ih =>
    rw [rising_step,rising_step]
    exact mul_le_mul ih (by gcongr) (by positivity) (rising_pos _ _ _).le

lemma rising_start (r : ℕ) : rising 0 0 r = r.factorial := by
  induction r with
  | zero => simp [rising]
  | succ r ih =>
    rw [rising_step,ih,Nat.factorial_succ]
    push_cast
    ring

lemma rising_on_support (E : EdgeSet k) (hr : r ≤ #(support U)) (hj : 1 ≤ j) :
    rising k j r * outsidePairs j ≤ rising k (j-1) r * pairCount E U j := by
  have hk : #(support U) ≤ k := by simpa using card_le_univ (support U)
  have h1 : 2 ≤ 2*(j:ℝ) := by exact_mod_cast (show 2 ≤ 2*j by omega)
  have h := pairPoly_le h1 (Nat.cast_nonneg r) (by exact_mod_cast hr.trans hk : (r:ℝ) ≤ k)
  rw [pairPoly_two] at h
  have hpoly : 0 < pairPoly (2*(j:ℝ)+k) := by
    have : 0 < 2*(j:ℝ)+k-1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    unfold pairPoly
    positivity
  have hcount : outsidePairs j + r*(2*(j:ℝ)) ≤ pairCount E U j := by
    apply le_trans _ (pair_lower _ _ _)
    rw [mul_left_comm,show 2*(#(support U):ℝ)*j = 2*(#(support U)* (j:ℝ)) by ring]
    have hru : (r:ℝ) ≤ #(support U) := by exact_mod_cast hr
    gcongr
  apply (mul_le_mul_iff_left₀ hpoly).mp
  rw [mul_right_comm,rising_pair k _ hj,mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left h (rising_pos _ _ _).le) ?_
  rw [← mul_assoc,mul_right_comm _ (pairPoly _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcount
    (rising_pos _ _ _).le) hpoly.le

lemma rising_below (hd : 1 ≤ d) (he : Target d E) (hu : U ⊆ E) (hj : 1 ≤ j) :
    rising k j (layer d #U) * outsidePairs j ≤
      rising k (j-1) (layer d #U) * pairCount E U j :=
  rising_on_support E (layer_bound hd he hu).1 hj

lemma top_pairs (hk : 1 ≤ k) (hd : 1 ≤ d) (he : Target d E) (j : ℕ) :
    pairCount E E j = pairPoly (2*(j:ℝ)+k) := by
  rw [pairCount,inside_all he hd,he.all_active hd,card_univ,Fintype.card_fin]
  have h : 2*(#(fullSet k):ℝ)+k=(k:ℝ)^2 := by exact_mod_cast full_size (size_two hk hd he)
  unfold outsidePairs pairPoly
  linarith

lemma rising_top (hk : 1 ≤ k) (hd : 1 ≤ d) (he : Target d E) (hj : 1 ≤ j) :
    rising 0 j k * outsidePairs j = rising 0 (j-1) k * pairCount E E j := by
  simpa [top_pairs hk hd he,pairPoly_two] using rising_pair 0 k hj

end LateClique
