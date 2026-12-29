module

public import LastCycles.Violation

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}
variable {T U : Stamps V y}
  {b c : Graph V → Stamps V y → ℝ}

lemma power_split (r : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)^r ≤ 2^r * (a^r + b^r) := by
  rcases le_total a b with h|h
  · refine (pow_le_pow_left₀ (by positivity) (show a+b ≤ 2*b by linarith) r).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  refine (pow_le_pow_left₀ (by positivity) (show a+b ≤ 2*a by linarith) r).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

lemma run_ceiling (hG : Valid d univ G) (l r i : ℕ) :
    run d (fun J => cycles l J ^ r) i G ≤ (cycles l G + cap d l * i)^r := by
  have hc := cap_nonneg d l
  induction i generalizing G with
  | zero => simp [run]
  | succ i ih =>
    rw [run]
    split
    · rename_i hn
      have hp : 0 < (#(options d univ G):ℝ) := by exact_mod_cast card_pos.mpr hn
      rw [div_le_iff₀ hp,mul_comm _ (#(options d univ G):ℝ),← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      rintro ⟨v,w⟩ h
      have hv := hG.link h
      refine (ih hv).trans (pow_le_pow_left₀
        (add_nonneg (cycles_nonneg _ _) (by positivity)) ?_ _)
      rw [Nat.cast_succ]
      linarith [cycles_link l hv]
    refine (ih hG).trans (pow_le_pow_left₀
      (add_nonneg (cycles_nonneg _ _) (by positivity)) ?_ _)
    rw [Nat.cast_succ]
    linarith

lemma run_nonneg (f : Graph V → ℝ) (h : ∀ J, 0 ≤ f J) (d i : ℕ) (G : Graph V) :
    0 ≤ run d f i G := by simpa only [run_const] using run_mono h d i G

lemma run_thaw (s : Stage d (I+t) G) (hI : 100*d^2 ≤ I) (hx : 0 ≤ x)
    (hy : 40*(I:ℝ) < Fintype.card V * poisson d y) (T : Stamps V y)
    (l r : ℕ) (c : ℝ) (hc : 1 ≤ c)
    (hs : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a+b)^r ≤ c * (a^r+b^r)) :
    run d (fun J => cycles l J ^ r) (I+t) G ≤
      c * (traced d I (fun J _ => cycles l J ^ r) t G T x + risk d l r I (I+t) G x) := by
  have hc0 := zero_le_one.trans hc
  induction t generalizing G T x
  all_goals
    by_cases hxy : y ≤ x
    · rw [traced_end _ _ _ _ _ _ hxy]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (risk_nonneg _ _ _ _ _ _ _)) hc0)
      exact le_mul_of_one_le_left (run_nonneg _
        (fun _ => pow_nonneg (cycles_nonneg _ _) _) _ _ _) hc
  ·
    have hv : ¬regularSpeed d (Fintype.card V) I x := by
      have hh := mul_le_mul_of_nonneg_left (poisson_antitone d hx (le_of_not_ge hxy))
        (Nat.cast_nonneg (Fintype.card V) (α:=ℝ))
      exact (hy.trans_le hh).not_ge
    rw [traced,ite_eq_right hxy]
    have hr := risk_violation (le_refl I) l r hv G
    exact (run_ceiling s.valid _ _ _).trans
      ((hs _ _ (cycles_nonneg _ _) (mul_nonneg (cap_nonneg _ _) (by positivity))).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hr) hc0))
  · rename_i t ih
    rw [traced,ite_eq_right hxy]
    split
    · have hi : I ≤ I+t := Nat.le_add_right _ _
      rw [Nat.add_succ,run,ite_eq_left s.live,div_le_iff₀ s.card_pos]
      refine (sum_le_sum fun p hp => ih (s.next (hI.trans hi) hp)
        (add_nonneg hx (step_nonneg d G)) (write T x p.1 p.2)).trans ?_
      rw [← mul_sum,sum_add_distrib,mul_assoc,add_mul,div_mul_cancel₀ _ s.card_pos.ne',
        mul_comm (risk _ _ _ _ _ _ _)]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (risk_step s hi l r x)) hc0
    rename_i h
    have hr := risk_violation (Nat.le_add_right I (t+1)) l r h G
    exact (run_ceiling s.valid _ _ _).trans
      ((hs _ _ (cycles_nonneg _ _) (mul_nonneg (cap_nonneg _ _) (by positivity))).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hr) hc0))

end LastCycles
