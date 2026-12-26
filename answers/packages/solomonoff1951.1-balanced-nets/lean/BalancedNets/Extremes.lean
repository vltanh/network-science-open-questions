module

public import BalancedNets.Exact
public import BalancedNets.Tracing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strict extremizers and the value at a concentrated list. -/

public section

namespace BalancedNets

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (p : Draw V)

theorem hit_endpoints (S T : Finset V) (hs : S.Nonempty) (ht : T.Nonempty)
    (hst : Disjoint S T) (hq : 0 < cap p Tᶜ) (hq' : cap p Tᶜ < 1)
    (t : ℕ) (htime : 0 < t) (d c : V → ℕ) (i : V)
    (hc : Balanced c) (hm : ∑ x, d x = ∑ x, c x) :
    (chance p S T t d = chance p S T t (pile i (∑ x, d x)) ↔ Concentrated d) ∧
    (chance p S T t d = chance p S T t c ↔ Balanced d) :=
  endpoints (F := chance p S T t)
    (hit_transfer_strict p S T hs ht hst hq hq' t htime) (hit_extrema p S T t) d c i hc hm

theorem fraction_endpoints (S : Finset V) (hs : S.Nonempty) (x : V) (hx : x ∉ S)
    (hq : 0 < cap p {x}ᶜ) (hq' : cap p {x}ᶜ < 1) (t : ℕ) (htime : 0 < t)
    (d c : V → ℕ) (i : V) (hc : Balanced c) (hm : ∑ v, d v = ∑ v, c v) :
    (fraction p S t d = fraction p S t (pile i (∑ v, d v)) ↔ Concentrated d) ∧
    (fraction p S t d = fraction p S t c ↔ Balanced d) :=
  endpoints (F := fraction p S t) (fraction_transfer_interior p S hs x hx hq hq' t htime)
    (fraction_extrema p S t) d c i hc hm

private lemma pile_loss (S T : Finset V) (hst : Disjoint S T)
    (t : ℕ) (ht : 0 < t) (u : V) (m : ℕ) :
    loss p S T t (pile u m) = if u ∈ S then cap p Tᶜ ^ m else 1 := by
  by_cases hu : u ∈ S
  · rw [ite_eq_left hu]
    have hm : ∑ x, pile u m x = m := by simp [pile]
    have he := mass_inside p (pile u m) Tᶜ
    rw [hm] at he
    rw [← he]
    apply sum_congr rfl
    intro g _
    by_cases hg : mass p (pile u m) g = 0
    · simp [hg]
    have hzero (x : V) (hx : x ≠ u) : g x = ∅ := by
      by_contra h
      exact hg (prod_eq_zero (mem_univ x) (by simp [pile, hx, row, h]))
    by_cases hh : Hit g S T t
    · have hn : ¬∀ x, g x ⊆ Tᶜ := by
        intro h
        obtain ⟨x, hx, y, hy, r⟩ := hh
        exact r.avoids h (disjoint_left.mp hst hx) hy
      simp [miss, hh, hn]
    · have ha : ∀ x, g x ⊆ Tᶜ := by
        intro x
        by_cases hx : x = u
        · subst x
          intro y hy
          rw [mem_compl]
          exact fun h => hh ⟨u, hu, y, h, (Route.step hy (.stop _ 0)).later ht⟩
        · rw [hzero x hx]
          exact empty_subset _
      simp [miss, hh, ha]
  · rw [ite_eq_right hu, ← mass_sum p (pile u m)]
    apply sum_congr rfl
    intro g _
    by_cases hg : mass p (pile u m) g = 0
    · simp [hg]
    have hh : ¬Hit g S T t := by
      rintro ⟨x, hx, y, hy, r⟩
      have hxu : x ≠ u := fun h => hu (h ▸ hx)
      have hzero : g x = ∅ := by
        by_contra h
        exact hg (prod_eq_zero (mem_univ x) (by simp [pile, hxu, row, h]))
      cases r with
      | stop => exact disjoint_left.mp hst hx hy
      | step h _ => simp [hzero] at h
    simp [miss, hh]

/-- At the concentrated extreme a hit requires the active vertex to be a seed. -/
theorem concentrated_chance (S T : Finset V) (hst : Disjoint S T) (t : ℕ)
    (ht : 0 < t) (i : V) (m : ℕ) :
    (Fintype.card V : ℝ) * chance p S T t (pile i m) =
      (S.card : ℝ) * (1 - cap p Tᶜ ^ m) := by
  let f := fun u => if u ∈ S then cap p Tᶜ ^ m else (1 : ℝ)
  have h (σ : Equiv.Perm V) : loss p S T t (assign σ (pile i m)) = f (σ i) := by
    have he : assign σ (pile i m) = pile (σ i) m := by
      funext x
      obtain ⟨y, rfl⟩ := σ.surjective x
      simp [assign, pile]
    rw [he, pile_loss p S T hst t ht]
  have hsum : ∑ σ : Equiv.Perm V, f (σ i) = ∑ σ : Equiv.Perm V, f (σ.symm i) :=
    Fintype.sum_equiv (Equiv.inv (Equiv.Perm V)) _ _ fun _ => rfl
  have hf : ∑ x, f x = (Fintype.card V : ℝ) - S.card * (1 - cap p Tᶜ ^ m) := by
    have he (x : V) : f x = 1 - (if x ∈ S then 1 - cap p Tᶜ ^ m else 0) := by
      by_cases hx : x ∈ S <;> simp [f, hx]
    simp only [he, sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, card_univ,
      nsmul_eq_mul, mul_one]
    ring
  have hP : 0 < (Fintype.card (Equiv.Perm V) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [chance, mul_sub, mul_one, ← mul_div_assoc]
  simp_rw [h]
  rw [hsum, sum_assignment f i, mul_div_cancel_left₀ _ hP.ne', hf]
  ring

/-- The minimum expected reached fraction for ordinary uniform lines. -/
theorem uniform_minimum [Nonempty V] (S : Finset V) (t : ℕ)
    (ht : 0 < t) (i : V) (m : ℕ) :
    let N := (Fintype.card V : ℝ)
    let s := (S.card : ℝ)
    N ^ 2 * fraction (uniform V) S t (pile i m) =
      s * (N + (N - s) * (1 - ((N - 1) / N) ^ m)) := by
  intro N s
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let K := s * (1 - ((N - 1) / N) ^ m)
  have he (x : V) : N * chance (uniform V) S {x} t (pile i m) =
      if x ∈ S then N else K := by
    by_cases hx : x ∈ S
    · have hh (g : Net V) : Hit g S {x} t := ⟨x, hx, x, mem_singleton_self _, .stop _ _⟩
      simp [chance, loss, miss, hh, hx]
    · rw [ite_eq_right hx, concentrated_chance (uniform V) S {x}
        (disjoint_singleton_right.mpr hx) t ht, uniform_cap, card_compl, card_singleton,
        Nat.cast_sub (show 1 ≤ Fintype.card V from Fintype.card_pos), Nat.cast_one]
  have hcompl : (univ.filter fun x => ¬x ∈ S) = Sᶜ := by ext; simp
  rw [fraction, pow_two, mul_assoc, mul_div_cancel₀ _ hN.ne', mul_sum]
  simp_rw [he]
  rw [sum_ite, filter_mem_eq_inter, univ_inter, hcompl, sum_const, sum_const, card_compl,
    nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (card_le_univ S)]
  unfold K N s
  ring

end BalancedNets
