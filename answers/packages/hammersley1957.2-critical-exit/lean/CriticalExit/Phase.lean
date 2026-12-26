module

public import CriticalExit.Tree

@[expose] public section

open Finset
open scoped Classical
namespace CriticalExit

variable {J : Type*} [Fintype J] {W : J → J → ℝ} {H : J → ℝ} {Z : ℕ → J → ℝ}

/-- Positivity of one row entry makes the inequality strict at a predecessor. -/
lemma advance (hw : ∀ i j, 0 ≤ W i j) (init : ∀ i, Z 0 i = H i)
    (rec : ∀ n i, Z (n+1) i = ∑ j, W i j * Z n j)
    (mono : ∀ i, Monotone fun n => Z n i) {i j : J} (edge : 0 < W i j)
    {n : ℕ} (strict : H j < Z n j) : H i < Z (n+1) i := by
  have hs : Z 1 i < Z (n+1) i := by
    rw [rec 0, rec n]
    exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (mono j (Nat.zero_le n)) (hw _ _))
      ⟨j, mem_univ _, mul_lt_mul_of_pos_left (by rw [init]; exact strict) edge⟩
  rw [← init i]
  exact lt_of_le_of_lt (mono i (Nat.zero_le 1)) hs

/-- A positive subinvariant vector on finitely many communicating types is
invariant if its iterates have a common upper bound along a cofinal sequence. -/
theorem rigidity (hw : ∀ i j, 0 ≤ W i j)
    (strong : ∀ i j, Relation.ReflTransGen (fun x y => 0 < W y x) i j)
    (pos : ∀ i, 0 < H i) (init : ∀ i, Z 0 i = H i)
    (rec : ∀ n i, Z (n+1) i = ∑ j, W i j * Z n j)
    (sub : ∀ i, H i ≤ ∑ j, W i j * H j)
    (bound : ∃ b : ℝ, ∀ n : ℕ, ∃ m ≥ n, ∀ i, Z m i ≤ b)
    (u : J) : H u = ∑ j, W u j * H j := by
  have : Nonempty J := ⟨u⟩
  have mon : ∀ n i, Z n i ≤ Z (n+1) i := by
    intro n
    induction n with
    | zero =>
      intro i
      simpa only [rec, init] using sub i
    | succ n ih =>
      intro i
      rw [rec (n+1), rec n]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hw _ _)
  have mono (i : J) : Monotone fun n => Z n i := monotone_nat_of_le_succ (fun n => mon n i)
  by_contra neq
  have start : H u < Z 1 u := by
    rw [rec 0]
    simp only [init]
    exact lt_of_le_of_ne (sub u) neq
  have all (i : J) : ∃ n, H i < Z n i := by
    induction strong u i with
    | refl => exact ⟨1, start⟩
    | tail _ e h =>
      obtain ⟨n,hn⟩ := h
      exact ⟨n+1, advance hw init rec mono e hn⟩
  choose t ht using all
  obtain ⟨k,_,hk⟩ := univ.exists_max_image t univ_nonempty
  let N := t k
  obtain ⟨z,_,hz⟩ := univ.exists_min_image (fun i => (Z N i - H i)/H i) univ_nonempty
  let c := (Z N z - H z)/H z
  have cp : 0 < c := div_pos (sub_pos.mpr ((ht z).trans_le (mono z (hk z (mem_univ z))))) (pos z)
  have add (i : J) : H i + c*H i ≤ Z N i := by
    have f : c ≤ (Z N i - H i)/H i := hz i (mem_univ _)
    linarith [(le_div_iff₀ (pos i)).mp f]
  have growth (n : ℕ) (i : J) : Z n i + c*H i ≤ Z (N+n) i := by
    induction n generalizing i with
    | zero => simpa [init] using add i
    | succ n ih =>
      rw [← Nat.add_assoc N n 1, rec n, rec (N+n)]
      refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub i) cp.le)) ?_
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      exact le_trans (le_of_eq (by ring : W i j * Z n j + c * (W i j * H j) =
        W i j * (Z n j + c * H j))) (mul_le_mul_of_nonneg_left (ih j) (hw i j))
  have lower (m : ℕ) : (m : ℝ) * (c * H u) ≤ Z (N*m) u := by
    induction m with
    | zero => simp [init, (pos u).le]
    | succ m ih =>
      rw [Nat.mul_succ, Nat.add_comm (N*m) N, Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add_left ih _).trans (growth (N*m) u)
  obtain ⟨b,hb⟩ := bound
  obtain ⟨m,hm⟩ := exists_nat_gt (b/(c*H u))
  obtain ⟨n,hn,hbound⟩ := hb (N*m)
  exact ((div_lt_iff₀ (mul_pos cp (pos u))).mp hm).not_ge
    ((lower m).trans ((mono u hn).trans (hbound u)))

theorem phase_row {K : Type*} (color : J → K) (next : K → K) (h : K → ℝ)
    (e : ∀ i j, W i j ≠ 0 → color j = next (color i))
    (eqn : ∀ i, h (color i) = ∑ j, W i j * h (color j)) (i : J) :
    (∑ j, W i j) * h (next (color i)) = h (color i) := by
  rw [sum_mul, eqn i]
  exact sum_congr rfl fun j _ => by
    by_cases z : W i j = 0
    · simp [z]
    · rw [e i j z]

/-- If each transition respects the phase vector, the entire expected layer is a ratio. -/
theorem periodic_layers {K : Type*} (color : J → K) (next : K → K) (h : K → ℝ)
    (e : ∀ i j, W i j ≠ 0 → color j = next (color i))
    (eqn : ∀ i, h (color i) = ∑ j, W i j * h (color j))
    (init : ∀ i, Z 0 i = 1) (rec : ∀ n i, Z (n+1) i = ∑ j, W i j * Z n j)
    (n : ℕ) (i : J) : Z n i * h (next^[n] (color i)) = h (color i) := by
  induction n generalizing i with
  | zero => simp [init]
  | succ n ih =>
    rw [rec, sum_mul, Function.iterate_succ_apply, eqn i]
    refine sum_congr rfl fun j _ => ?_
    by_cases z : W i j = 0
    · simp [z]
    · rw [← e i j z, mul_assoc, ih j]

end CriticalExit
