module

public import EdgeOrders.LastRank

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

/-- Elementary factorial bounds with a logarithmic gap. -/
theorem factorialWindow (q : ℕ) (hq : 0 < q) :
    let A := (q:ℝ)*Real.log q - q + 1
    A ≤ Real.log (q.factorial:ℝ) ∧ Real.log (q.factorial:ℝ) ≤ A + Real.log q := by
  dsimp only
  change 1 ≤ q at hq
  induction q,hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
    have hx := Real.log_le_sub_one_of_pos (show 0 < ((q:ℝ)+1)/q by positivity)
    have hy := Real.log_le_sub_one_of_pos (show 0 < (q:ℝ)/(q+1:ℝ) by positivity)
    rw [Real.log_div (by positivity) hp.ne',le_sub_iff_add_le,le_div_iff₀ hp] at hx
    rw [Real.log_div hp.ne' (by positivity),le_sub_iff_add_le,le_div_iff₀ (by positivity)] at hy
    rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
      Nat.cast_succ]
    constructor <;> linarith

private theorem main_term {n d m q : ℕ} (hd : 1 ≤ d) (he : n*d = 2*m) (hn : d < n)
    (hq : 0 < q) :
    2*Real.log ((2*q).factorial:ℝ) - 2*q*Real.log 2 -
      Real.log (q.factorial:ℝ) - q*Real.log m ≤
    q*(Real.log ((d:ℝ)^2/n)+3*Real.log (2*(q:ℝ)/d)-3) + 1 + 2*Real.log (2*q) := by
  have hh := (factorialWindow (2*q) (by omega)).2
  push_cast at hh
  have hh' := (factorialWindow q hq).1
  have h₁ : (n:ℝ)*d = 2*m := by exact_mod_cast he
  have h₂ : 0 < (d:ℝ) := by positivity
  have h₃ : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have h₄ : 0 < (m:ℝ) := by nlinarith
  have hh₀ : Real.log (n:ℝ)+Real.log (d:ℝ) = Real.log 2+Real.log (m:ℝ) := by
    rw [←Real.log_mul h₃.ne' h₂.ne',h₁,Real.log_mul (by norm_num) h₄.ne']
  have ht := congrArg (fun x => (q:ℝ)*x) hh₀
  rw [Real.log_div (by positivity) h₃.ne',Real.log_div (by positivity) h₂.ne',
    Real.log_pow,Real.log_mul (by norm_num) (by positivity)]
  rw [Real.log_mul (by norm_num) (by positivity)] at hh
  norm_num
  linarith only [hh,hh',ht]

theorem terminalCost_pos {n q : ℕ} (d : ℕ) (L : ℝ) {a z : ℝ} (hn : 0 < n)
    (ha : 0 < a) (hz : 0 < z) : 0 < terminalCost n d q L a z := by
  have hi := pairings_pos q
  have hj := zero_lt_one.trans_le (degreeSeries_ge_one q ha)
  have hh := zero_lt_one.trans_le (degreeSeries_ge_one q hz)
  unfold terminalCost
  positivity

private theorem log_pairings (q : ℕ) :
    Real.log (pairings q) =
      Real.log ((2*q).factorial : ℝ) - q*Real.log 2 - Real.log (q.factorial : ℝ) := by
  have hh := congrArg Real.log (pairing_factorial q)
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) (pairings_pos _).ne'] at hh
  linarith

private theorem log_terminal {n : ℕ} (d q : ℕ) (L : ℝ) {a z : ℝ}
    (hn : 0 < n) (ha : 0 < a) (hz : 0 < z) :
    Real.log (terminalCost n d q L a z) =
      2*Real.log ((2*q).factorial:ℝ) - 2*q*Real.log 2 - Real.log (q.factorial:ℝ) +
      Real.log n + spill q L*Real.log (z/a) - 2*q*Real.log z +
      (d+1:ℝ)*Real.log (degreeSeries q z) + (n-(d+1):ℕ)*Real.log (degreeSeries q a) := by
  have hi := pairings_pos q
  have hj := zero_lt_one.trans_le (degreeSeries_ge_one q ha)
  have hh := zero_lt_one.trans_le (degreeSeries_ge_one q hz)
  unfold terminalCost
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow,
    log_pairings]
  push_cast
  ring

/-- Terminal generating function estimate with an explicit logarithmic loss. -/
theorem terminalLog (n d m q : ℕ) (L a z : ℝ)
    (hd : 1 ≤ d) (he : n*d = 2*m) (hn : d < n) (hq : 0 < q) (ha : 0 < a) (haz : a ≤ z) :
    let θ := 2*(q:ℝ)/d
    let T := terminalCost n d q L a z
    0 < T ∧ Real.log T - q*Real.log m ≤
      q*(Real.log ((d:ℝ)^2/n)+3*Real.log θ-3-2*Real.log z) +
      d*Real.log (degreeSeries q z) +
      (1 + 2*Real.log (2*q) + Real.log n + spill q L*Real.log (z/a) +
        Real.log (degreeSeries q z) + n*Real.log (degreeSeries q a)) := by
  have hn' : 0 < n := by omega
  refine ⟨terminalCost_pos _ _ hn' ha (ha.trans_le haz),?_⟩
  rw [log_terminal _ _ _ hn' ha (ha.trans_le haz)]
  have hh := main_term hd he hn hq
  have ht := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le n (d+1)))
    (Real.log_nonneg (degreeSeries_ge_one q ha))
  linarith only [hh,ht]

end EdgeOrders
