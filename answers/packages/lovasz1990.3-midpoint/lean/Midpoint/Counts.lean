module

public import Midpoint.Interval

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Midpoint

variable {X I : Type}

theorem prefixEq (q x N j : ℕ) (hx : x < q) (hN : 0 < N) (hj : j ≤ q) :
    ((range N).filter fun b => (x+q*b)/N < j) = range (cuts q x N j) := by
  have hq : 0 < q := by omega
  ext b
  simp only [mem_filter,mem_range]
  have hb : (x+q*b)/N < j ↔ b < cuts q x N j := by
    rw [Nat.div_lt_iff_lt_mul hN,cuts,Nat.lt_div_iff_mul_lt hq,mul_comm j N,mul_comm b q]
    omega
  rw [hb]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  by_contra hn
  have ht := (Nat.div_lt_iff_lt_mul hN).mp (hb.mpr h)
  have hl := Nat.mul_le_mul hj (show N ≤ b by omega)
  omega

theorem quotientStep (q a b : ℕ) (hq : 0 < q) :
    (a+b)/q = a/q+b/q ∨ (a+b)/q = a/q+b/q+1 := by
  have hm : (a%q+b%q)/q < 2 := by
    rw [Nat.div_lt_iff_lt_mul hq]
    have ha := Nat.mod_lt a hq
    have hb := Nat.mod_lt b hq
    omega
  have he : a+b = (a%q+b%q) + q*(a/q+b/q) := by
    rw [mul_add]
    have ha := Nat.mod_add_div a q
    have hb := Nat.mod_add_div b q
    omega
  rw [he,Nat.add_mul_div_left _ _ hq]
  have hpos := Nat.zero_le ((a%q+b%q)/q)
  omega

/-- The sizes of code fibres are successive differences of the cut positions. See `lem:tally`. -/
theorem tally (q x N j : ℕ) (hx : x < q) (hN : 0 < N) (hj : j < q) :
    cuts q x N (j+1) = cuts q x N j + bins q x N j ∧
      (bins q x N j = N/q ∨ bins q x N j = N/q+1) := by
  have hq : 0 < q := by omega
  have h₁ := prefixEq q x N j hx hN hj.le
  have h₂ := prefixEq q x N (j+1) hx hN hj
  have he : cuts q x N (j+1) = cuts q x N j + bins q x N j := by
    let low := (range N).filter fun b => (x+q*b)/N < j
    let eq := (range N).filter fun b => (x+q*b)/N = j
    have hd : Disjoint low eq := by
      apply disjoint_left.mpr
      intro b hb he'
      exact ((mem_filter.mp hb).2).ne (mem_filter.mp he').2
    have hu : low ∪ eq = range (cuts q x N (j+1)) := by
      rw [← h₂]
      ext b
      simp only [low,eq,mem_union,mem_filter,mem_range]
      omega
    have hc := card_union_of_disjoint hd
    rw [hu,card_range,show low = _ from h₁,card_range] at hc
    exact hc
  refine ⟨he,?_⟩
  have step := quotientStep q (N*j+(q-1-x)) N hq
  unfold cuts at he
  rw [show N*(j+1)+(q-1-x)=N*j+(q-1-x)+N by ring] at he
  omega

theorem ends (q x N : ℕ) (hx : x < q) : cuts q x N 0 = 0 ∧ cuts q x N q = N := by
  have hq : 0 < q := by omega
  have h : (q-1-x)/q = 0 := Nat.div_eq_of_lt (by omega)
  unfold cuts
  rw [mul_zero,zero_add,h,mul_comm N q,add_comm (q*N),Nat.add_mul_div_left _ _ hq,h,zero_add]
  exact ⟨rfl,rfl⟩

def delta (q x N j : ℕ) : ℤ := (q : ℤ) * bins q x N j - N

theorem mass (q x N : ℕ) (hx : x < q) (hN : 0 < N) :
    (∑ j ∈ range q, delta q x N j) = 0 := by
  let F := fun j => (q : ℤ) * cuts q x N j - (N : ℤ)*j
  calc
    _ = ∑ j ∈ range q, (F (j+1) - F j) := by
      refine sum_congr rfl ?_
      intro j hj
      have h := (tally q x N j hx hN (mem_range.mp hj)).1
      unfold F delta
      rw [h]
      push_cast
      ring
    _ = 0 := by
      rw [sum_range_sub]
      obtain ⟨hl,hr⟩ := ends q x N hx
      unfold F
      rw [hl,hr]
      push_cast
      ring

theorem deviations (q x N j : ℕ) (hx : x < q) (hN : 0 < N) (hj : j < q) :
    let r : ℤ := (N%q : ℕ)
    (q : ℤ) * |delta q x N j| =
      ((q : ℤ)-2*r) * delta q x N j + 2*r*((q : ℤ)-r) := by
  dsimp only
  have he : (q : ℤ) * (↑(N/q : ℕ) : ℤ) + (↑(N%q : ℕ) : ℤ) = N := by
    exact_mod_cast Nat.div_add_mod N q
  have hq : 0 < q := by omega
  have hrem := Nat.mod_lt N hq
  rcases (tally q x N j hx hN hj).2 with h | h
  · have hd : delta q x N j = - (↑(N%q : ℕ) : ℤ) := by
      unfold delta
      rw [h]
      omega
    rw [hd,abs_of_nonpos (by omega)]
    ring
  · have hd : delta q x N j = (q : ℤ) - (↑(N%q : ℕ) : ℤ) := by
      unfold delta
      rw [h]
      rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one]
      omega
    rw [hd,abs_of_nonneg (by omega)]
    ring

/-- The scaled total variation is independent of the initial label. See `thm:profile`. -/
theorem profile (q x N : ℕ) (hx : x < q) (hN : 0 < N) :
    (∑ j ∈ range q, |(q : ℤ) * bins q x N j - N|) =
      (2 : ℤ) * (N % q : ℕ) * ((q : ℤ) - (N % q : ℕ)) := by
  let r : ℤ := (N%q : ℕ)
  change (∑ j ∈ range q, |delta q x N j|) = 2*r*((q : ℤ)-r)
  apply mul_left_cancel₀ (show (q : ℤ) ≠ 0 by omega)
  rw [mul_sum]
  calc
    _ = ∑ j ∈ range q, (((q : ℤ)-2*r) * delta q x N j + 2*r*((q : ℤ)-r)) := by
      exact sum_congr rfl fun j hj => deviations q x N j hx hN (mem_range.mp hj)
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,mass q x N hx hN,mul_zero,zero_add,
        sum_const,card_range,nsmul_eq_mul]

/-- The last code bin has the upper possible size. See `lem:last`. -/
theorem lastBin (q N : ℕ) (hq : 0 < q) (hN : 0 < N) :
    bins q (q-1) N (q-1) = N/q + if N % q = 0 then 0 else 1 := by
  have hx : q-1 < q := by omega
  obtain ⟨he,hc⟩ := tally q (q-1) N (q-1) hx hN hx
  rw [Nat.sub_add_cancel hq,(ends q (q-1) N hx).2] at he
  unfold cuts at he
  rw [Nat.sub_self,add_zero] at he
  have hx' := congrArg (fun a => q*a) he
  rw [mul_add] at hx'
  have hqr := Nat.div_add_mod (N*(q-1)) q
  have hrem := Nat.mod_lt (N*(q-1)) hq
  have heq : N*(q-1) + N = q*N := by
    rw [← Nat.mul_succ,show (q-1).succ = q by omega,mul_comm]
  have hr := Nat.div_add_mod N q
  have hN' := Nat.mod_lt N hq
  rcases hc with h | h
  · rw [h] at hx' ⊢
    split <;> omega
  · rw [h,mul_add,mul_one] at hx'
    rw [h]
    split <;> omega

/-- Moving a last-bin atom to an endpoint has a fixed discrepancy cost. See `lem:change`. -/
theorem endpointChange (q N : ℕ) (hq : 0 < q) (hN : 0 < N) :
    let c : ℤ := bins q (q-1) N (q-1)
    (q : ℤ) + |(q : ℤ) * (c-1) - N| - |(q : ℤ) * c - N| =
      if N % q = 0 then 2 * (q : ℤ) else 2 * ((N % q : ℕ) : ℤ) := by
  dsimp only
  have he : (q : ℤ) * (↑(N/q : ℕ) : ℤ) + (↑(N%q : ℕ) : ℤ) = N := by
    exact_mod_cast Nat.div_add_mod N q
  have hrem := Nat.mod_lt N hq
  rw [lastBin q N hq hN]
  split
  next h =>
    rw [h] at he
    rw [Nat.add_zero,mul_sub,mul_one,abs_of_nonpos (by omega),abs_of_nonneg (by omega)]
    omega
  next h =>
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,mul_add,mul_one,
      abs_of_nonpos (by omega),abs_of_nonneg (by omega)]
    omega

end Midpoint
