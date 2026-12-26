module

public import Permeability.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

public section

open Finset
namespace Permeability

variable {s t : Pattern} {k : ℕ} {B F : ℕ → ℤ}

private theorem corner (hk : k ≠ 0)
    (e : 2^k * bit s k + bit s (-(k : ℤ)) =
      2^k * bit t k + bit t (-(k : ℤ))) :
    s k = t k ∧ s (-(k : ℤ)) = t (-(k : ℤ)) := by
  have bound : 2 ≤ (2 : ℤ)^k := by exact_mod_cast Nat.le_self_pow hk 2
  unfold bit at e
  cases a : s k <;> cases b : t k <;> cases c : s (-(k : ℤ)) <;>
    cases d : t (-(k : ℤ)) <;> simp [a, b, c, d] at e ⊢ <;> omega

private theorem interior (k : ℕ)
    (same : ∀ i : ℤ, -(k : ℤ) < i → i < k → s i = t i) :
    (∑ j ∈ range k, (2 : ℤ)^(k-1-j) * bit s (k-1-2*(j : ℤ))) =
    ∑ j ∈ range k, (2 : ℤ)^(k-1-j) * bit t (k-1-2*(j : ℤ)) := by
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  unfold bit
  rw [same _ (by omega) (by omega)]

theorem shell_window (s t : Pattern) (k : ℕ) :
    (∀ j ≤ k, shell s j = shell t j) ↔ Agrees s t k := by
  constructor
  · induction k with
    | zero =>
      intro e i a b
      have h := e 0 (le_refl _)
      have : i = 0 := by omega
      subst i
      cases c : s 0 <;> cases d : t 0 <;> simp [shell, bit, c, d] at h ⊢
    | succ k ih =>
      intro e
      have w := ih fun j hj ↦ e j (by omega)
      have h := e (k+1) (le_refl _)
      simp only [shell, Nat.succ_ne_zero, ite_false] at h
      rw [interior (s := s) (t := t) (k+1) (fun i a b ↦ w i (by omega) (by omega))] at h
      have ends := corner (s := s) (t := t) (Nat.succ_ne_zero k) (add_right_cancel h)
      intro i a b
      by_cases z : i = (↑(k+1 : ℕ) : ℤ)
      · exact z.symm ▸ ends.1
      by_cases z' : i = -(↑(k+1 : ℕ) : ℤ)
      · exact z'.symm ▸ ends.2
      exact w i (by omega) (by omega)
  · intro w j hj
    by_cases c : j = 0
    · subst j
      simp [shell, bit, w 0 (by omega) (by omega)]
    simp only [shell, c, ite_false]
    rw [interior (s := s) (t := t) j (fun i a b ↦ w i (by omega) (by omega))]
    simp only [bit, w j (by omega) (by omega), w (-↑j) (by omega) (by omega)]

private theorem response_eq (w : Agrees s t k) (n : ℕ) (hn : n / 2 ≤ k) :
    response B F s n = response B F t n := by
  unfold response
  congr 1
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [(shell_window s t k).mpr w j (by omega)]

private theorem triangular (nz : F 0 ≠ 0)
    (e : ∀ j ≤ k, response B F s (2*j) = response B F t (2*j)) :
    ∀ j ≤ k, shell s j = shell t j := by
  induction k with
  | zero =>
    intro j hj
    have z : j = 0 := by omega
    subst j
    have h := e 0 le_rfl
    simpa [response, nz] using h
  | succ k ih =>
    intro j hj
    have w := ih fun i hi ↦ e i (by omega)
    by_cases l : j ≤ k
    · exact w j l
    have h := e j hj
    unfold response at h
    have a : 2*j/2 = j := by omega
    rw [a, sum_range_succ, sum_range_succ] at h
    have q : (∑ i ∈ range j, shell s i * F (2*j-2*i)) =
        ∑ i ∈ range j, shell t i * F (2*j-2*i) := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [w i (by omega)]
    rw [q, Nat.sub_self] at h
    exact mul_right_cancel₀ nz (add_left_cancel (add_left_cancel h))

/-- Even offsets from the first differing coefficient recover the entire
centered word through the corresponding radius. -/
theorem decode (nz : F 0 ≠ 0) (s t : Pattern) (k : ℕ) :
    (∀ j ≤ k, response B F s (2*j) = response B F t (2*j)) ↔ Agrees s t k :=
  ⟨fun e ↦ (shell_window s t k).mp (triangular nz e),
    fun w j hj ↦ response_eq w _ (by omega)⟩

theorem full_window (nz : F 0 ≠ 0) (s t : Pattern) (n : ℕ) :
    (∀ j ≤ n, response B F s j = response B F t j) ↔ Agrees s t (n/2) :=
  ⟨fun e ↦ (decode (B := B) nz s t (n/2)).mp (fun j hj ↦ e (2*j) (by omega)),
    fun w j hj ↦ response_eq w _ (by omega)⟩


theorem periodic_decode (nz : F 0 ≠ 0) (s t : Pattern) (P : ℕ) (hp : 0 < P)
    (hs : ∀ i, s i = s (i % (P : ℤ))) (ht : ∀ i, t i = t (i % (P : ℤ)))
    (e : ∀ j ≤ P / 2, response B F s (2*j) = response B F t (2*j)) :
    s = t := by
  have w := (decode nz s t _).mp e
  funext i
  let a : ℤ := i % P
  have pos : 0 < (P : ℤ) := by omega
  have b : 0 ≤ a := Int.emod_nonneg i pos.ne'
  have c : a < P := Int.emod_lt_of_pos i pos
  rw [hs i, ht i]
  change s a = t a
  by_cases d : a ≤ (↑(P/2 : ℕ) : ℤ)
  · exact w a (by omega) d
  have g := w (a-P) (by omega) (by omega)
  rw [hs (a-P), ht (a-P), Int.sub_emod_right, Int.emod_eq_of_lt b c] at g
  exact g

end Permeability
