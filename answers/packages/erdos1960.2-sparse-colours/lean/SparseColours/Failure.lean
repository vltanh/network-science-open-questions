module

public import SparseColours.Pushforward

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

namespace Frame

variable (p : Frame V)
variable {u : V} {U : Finset V} {j : ℕ}

/-- The quotient test charges only inputs in which the representative is unused.
An internal pair has the same effect on the test as exceeding the budget. -/
def failure (r : ℕ) (u : V) (U : Finset V) (x : Graph V) : ℝ :=
  if degree (incident u) x = 0 ∧
    ¬ (clean u U x ∧ opt p.q (foldGraph u U x) ≤ r) then
      p.paid r (rest (meets U) x) else 0

def erasedPay (r : ℕ) (u : V) (x : Graph V) := p.paid r (rest (incident u) x)

def price (r : ℕ) (u : V) (U : Finset V) (x : Graph V) (e : Pair V) : ℝ :=
  if clean u U x then p.erasedPay r u (foldGraph u U x) *
    ((if internal U e then 1 else 0) + (if valid u U e then flag (incident u) (foldEdge u U e) *
      charged p.q r (foldGraph u U x) (foldEdge u U e) else 0))
  else 0

lemma failure_nn (r : ℕ) (u : V) (U : Finset V) (x : Graph V) :
    0 ≤ p.failure r u U x := by
  unfold failure
  split
  · exact p.paid_nn _ _
  · exact le_rfl

lemma failure_zero (r : ℕ) (u : V) (U : Finset V) (x : Graph V)
    (h : degree (meets U) x = 0) : p.failure r u U x = 0 := by
  unfold failure
  split
  · rename_i hh
    have hc := fold_free hh.1 h
    have hn : ¬ opt p.q x ≤ r := fun hx => hh.2 ⟨hc.1,by rw [hc.2]; exact hx⟩
    simp [paid,rest_zero _ h,hn]
  · rfl

lemma erasedPay_nn (r : ℕ) (u : V) (x : Graph V) : 0 ≤ p.erasedPay r u x :=
  p.paid_nn _ _

lemma erasedPay_le (r : ℕ) (u : V) (x : Graph V) : p.erasedPay r u x ≤ p.off r u x := by
  unfold erasedPay paid
  split
  · exact le_rfl
  · exact p.off_nn _ _ _

lemma price_nn (r : ℕ) (u : V) (U : Finset V) (x : Graph V) (e : Pair V) :
    0 ≤ p.price r u U x e := by
  unfold price
  split
  · refine mul_nonneg (p.erasedPay_nn _ _ _) (add_nonneg ?_ ?_)
    · split <;> norm_num
    · split
      · exact mul_nonneg (flag_nn _ _) (charged_nonneg _ _ _ _)
      · exact le_rfl
  · exact le_rfl

lemma failure_step (r : ℕ) (u : V) (U : Finset V) (x : Graph V) (e : Pair V)
    (h : meets U e = true) :
    p.failure r u U (e ::ₘ x) ≤ p.failure r u U x + p.price r u U x e := by
  rw [failure]
  split
  · rename_i hh
    have ha := isolated _ hh.1 e (Multiset.mem_cons_self _ _)
    have hx : degree (incident u) x = 0 := (absent_step _ ha x).1.symm.trans hh.1
    rw [(incident_step _ h x).2.1]
    by_cases hok : clean u U x ∧ opt p.q (foldGraph u U x) ≤ r
    · refine le_trans ?_ (le_add_of_nonneg_left (p.failure_nn r u U x))
      rw [price,ite_eq_left hok.1,erasedPay,folded_rest hok.1]
      by_cases hi : internal U e
      · have hv : ¬ valid u U e := fun hv => hv.2 hi
        simp [hi,hv]
      · have hv : valid u U e := ⟨ha,hi⟩
        have hbad : r < opt p.q (foldEdge u U e ::ₘ foldGraph u U x) :=
          lt_of_not_ge fun hg => hh.2 ⟨clean_cons.mpr ⟨hv,hok.1⟩,by rw [fold_cons]; exact hg⟩
        have hc : opt p.q (foldGraph u U x) = r ∧
            fatal p.q (foldGraph u U x) (foldEdge u U e) := by
          have := opt_succ p.q (foldGraph u U x) (foldEdge u U e)
          exact ⟨by omega,hok.2.trans_lt hbad⟩
        simp only [ite_eq_right hi,ite_eq_left hv,flag,(folded_root hv).mpr h,
          ite_true,charged,ite_eq_left hc,zero_add,mul_one,le_refl]
    · rw [failure,ite_eq_left ⟨hx,hok⟩]
      exact le_add_of_nonneg_right (p.price_nn _ _ _ _ _)
  · exact add_nonneg (p.failure_nn _ _ _ _) (p.price_nn _ _ _ _ _)


def test (r j : ℕ) (u : V) (x : Graph V) :=
  (2 / Fintype.card V : ℝ) * ((2 / Fintype.card V) * (j:ℝ)^2 * p.erasedPay r u x +
    ((j:ℝ)+1) * p.danger r u x)

lemma test_nn (r j : ℕ) (u : V) (x : Graph V) : 0 ≤ p.test r j u x :=
  mul_nonneg (by positivity) (add_nonneg
    (mul_nonneg (by positivity) (p.erasedPay_nn _ _ _))
    (mul_nonneg (by positivity) (p.danger_nn _ _ _)))

lemma price_average (r : ℕ) (u : V) (hU : U.card ≤ j) (x : Graph V) :
    avg (fun e => flag (meets U) e * p.price r u U x e) ≤
      pull u U (p.test r j u) x := by
  have hh (e : Pair V) : flag (meets U) e * p.price r u U x e ≤ p.price r u U x e := by
    unfold flag
    split
    · simp
    · rw [zero_mul]
      exact p.price_nn _ _ _ _ _
  refine (avg_le hh).trans ?_
  unfold price
  by_cases hc : clean u U x
  · simp only [ite_eq_left hc,mul_avg,avg_add,pull]
    refine (mul_le_mul_of_nonneg_left (add_le_add (p.internal_bound hU)
      (p.folded_hazard r u hU (foldGraph u U x))) (p.erasedPay_nn _ _ _)).trans ?_
    rw [mul_add]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (p.erasedPay_le r u (foldGraph u U x)) (mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (p.hazard_nn _ _ _))))).trans_eq ?_
    unfold test danger
    ring
  · simp only [ite_eq_right hc,pull,avg_zero,le_refl]

lemma failure_bound (r : ℕ) (u : V) (hU : U.card ≤ j) :
    mass p.L (p.failure r u U) ≤
    Real.exp (j * p.A) * (p.L * mass p.L (tilt u j (p.test r j u))) := by
  have hm (x : Graph V) (e : Pair V) : 0 ≤ flag (meets U) e * p.price r u U x e :=
    mul_nonneg (flag_nn _ _) (p.price_nn _ _ _ _ _)
  refine (losses _ _ _ (p.failure_nn r u U) (p.price_nn r u U)
    (p.failure_zero r u U) (p.failure_step r u U)).trans ?_
  refine mul_le_mul (Real.exp_le_exp.mpr (p.touches U hU)) ?_
    (mass_nonneg _ (mark_nonneg hm)) (Real.exp_pos _).le
  refine (mass_mark p.L hm).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine (mass_mono (fun x => avg_nonneg (hm x)) (Nat.sub_le p.L 1)).trans ?_
  exact (mass_le _ (p.price_average r u hU)).trans (fold_mass _ u hU (p.test_nn _ _ _))

end Frame

end SparseColours.Occ
