module

public import CriticalExit.Comparison
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Finset
open scoped Classical
namespace CriticalExit


variable {V I : Type*} {a b p q w f : ℝ} {M n : ℕ}

lemma power_line (hb : 1 ≤ b) {k : ℕ} (hk : k ≤ M) :
    b^k ≤ 1+((b-1)*b^M)*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (Nat.le_of_succ_le hk))
      (sub_nonneg.mpr hb)
    rw [Nat.cast_succ, pow_succ]
    linarith [ih (Nat.le_of_succ_le hk)]

theorem secant (hb : 1 ≤ b) (hM : 0 < M) {k : ℕ} (hk : k ≤ M) :
    b^k ≤ 1+((b^M-1)/M)*k := by
  have he : M * (b^k-1) ≤ (b^M-1)*k := by
    clear hM
    induction M, hk using Nat.le_induction with
    | base => exact le_of_eq (mul_comm _ _)
    | succ m hm ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [power_line hb hm]
  have pos : (0 : ℝ) < M := by exact_mod_cast hM
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ pos]
  linarith

namespace Medium
variable (G : Medium V I)

theorem cutoff (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (ha : 1 ≤ a) (hw : 1 ≤ w)
    (cap : ∀ u, #(G.layer u n) ≤ M)
    (localBound : ∀ s : Finset I, ∀ U : Finset V, ∀ x,
      avg (p*q) s (fun o => (w*a^((n+1)*M))^#(G.fresh n U x o)) ≤ w)
    (gain : 1 < a*q) (x : V) : p ≤ G.critical x := by
  refine le_csSup ⟨1,fun _ h => h.1.2⟩ ⟨hp,fun t ht => ?_⟩
  have pos : 0 < 1-t := sub_pos.mpr ht
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (a^#(G.ball x n)*w/(1-t)) gain
  have e := (div_lt_iff₀ pos).mp (hk.trans_le (pow_le_pow_right₀ gain.le (Nat.le_succ k)))
  have g := G.compare hp hq ha hw cap localBound (G.incident (G.ball x k)) (G.center x (k+1))
  have s := (G.escape_bound hp gain.le x k).trans g
  have h := lt_of_mul_lt_mul_left (s.trans_lt e) (pow_nonneg (zero_le_one.trans gain.le) _)
  exact ⟨k,by linarith⟩

theorem response_bound (h0 : 0 < p) (h1 : p ≤ 1) (hf : G.response p n ≤ f)
    (cap : ∀ u, #(G.layer u n) ≤ M)
    {d : ℝ} (hd : 0 ≤ d) (line : ∀ k : ℕ, k ≤ M → b^k ≤ 1+d*k)
    (ha : 1 ≤ a) (hw : 1 ≤ 1+d*f) (budget : (1+d*f)*a^((n+1)*M) ≤ b)
    (r : ℝ) (hr : p ≤ r) (hr1 : r ≤ 1) (hra : r < a*p) (x : V) :
    r ≤ G.critical x := by
  have r0 := h0.trans_le hr
  have qok : p/r ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg h0.le r0.le, (div_le_one r0).mpr hr⟩
  have eq : r*(p/r) = p := mul_div_cancel₀ _ r0.ne'
  have ha0 := zero_le_one.trans ha
  refine G.cutoff ⟨r0.le,hr1⟩ qok ha hw cap ?_ ?_ x
  · rw [eq]
    intro s U v
    have hh := le_trans (le_iSup (fun u : V =>
      (exits G.edge (G.incident (G.ball u n)) p (G.ball u n) (G.layer u n) u : EReal)) v) hf
    have ht := G.fresh_power ⟨h0.le,h1⟩ s U cap hd line (EReal.coe_le_coe_iff.mp hh)
      (le_refl _)
    exact le_trans (avg_mono ⟨h0.le,h1⟩ (fun o _ => pow_le_pow_left₀
      (mul_nonneg (zero_le_one.trans hw) (pow_nonneg ha0 _)) budget _)) ht
  · rw [← mul_div_assoc, one_lt_div r0]
    exact hra

end Medium
end CriticalExit
