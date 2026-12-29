module

public import LastCycles.Transport

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A V : Type} [Fintype A] [Fintype V]
  {d n k M i t : ℕ} {x h S : ℝ}
  {E H : Finset (A × A)} {q : A → ℕ} {f : A ↪ V} {G J : Graph V}
  {a b : A} {u v : V} {e : A × A} {R : Profile A}
variable {m η c C : ℝ}

variable {P Y Z : Graph V → ℝ} {W B : ℝ → ℝ} {D δ : ℝ}

lemma compare_next (_s : Stage d i G) {a b z : ℝ}
    (hp : |a + mean d G Y - b| ≤ z)
    (hh : ∀ u v, (u,v) ∈ options d univ G →
      |P (link G u v)-Y (link G u v)| ≤ Z (link G u v)) :
    |a + mean d G P - b| ≤ z + mean d G Z := by
  have hm := (mean_abs d G (fun J => P J-Y J)).trans (mean_le hh)
  rw [mean_sub _ _ P Y] at hm
  rw [show a + mean d G P - b = (a + mean d G Y - b) + (mean d G P - mean d G Y) by ring]
  exact (abs_add_le _ _).trans (add_le_add hp hm)

def allowance (C D S x : ℝ) := D*exp ((C+1)*(S+1-x))

lemma allowance_large (hc : 0 ≤ c) (hD : 1 ≤ D) (hx : x ≤ S+1) :
    1 ≤ allowance c D S x :=
  one_le_mul_of_one_le_of_one_le hD
    (Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr hx)))

lemma allowance_step (hc : 0 ≤ c) (hD : 0 ≤ D) (hx : x ≤ S)
    (hh : 0 < h) (hs : h ≤ 1) :
    h*D + allowance c D S (x+h)*(1+c*h) ≤ allowance c D S x := by
  have he : 1 ≤ exp ((c+1)*(S+1-(x+h))) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (by linarith))
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((c+1)*h))
    (mul_nonneg hD (Real.exp_pos ((c+1)*(S+1-(x+h)))).le)
  rw [mul_assoc D _ (exp _),← Real.exp_add,show
    (c+1)*(S+1-(x+h))+(c+1)*h=(c+1)*(S+1-x) by ring] at h₁
  unfold allowance
  linarith [mul_le_mul_of_nonneg_left he (mul_nonneg hh.le hD)]

def account (d : ℕ) (m S η D C : ℝ) (E : Finset (A × A)) (f : A ↪ V)
    (t : ℕ) (G : Graph V) (x : ℝ) :=
  allowance (fundGrowth d m (#E)) D S x * fund E f d η G x +
    C * track d early t G (S-x)

omit [Fintype A] in
lemma account_advance (s : Bulk d i m G) (he : oriented E) (f : A ↪ V)
    (hx : 0 ≤ x) (hS : x < S) (hη : 0 < η)
    (hs : stepSize d G ≤ η) (hs' : stepSize d G ≤ η^2)
    (hD : 1 ≤ D) (t : ℕ) (C : ℝ) :
    stepSize d G * D * fund E f d η G x +
      mean d G (fun J => account d m S η D C E f t J (x+stepSize d G)) ≤
        account d m S η D C E f (t+1) G x := by
  let A' := fundGrowth d m (#E)
  let h := stepSize d G
  have hh : h ≤ 1 := by unfold h; linarith [s.step_small]
  have hc : 0 ≤ A' := fundGrowth_nonneg d s.posM.le _
  have ha := allowance_large hc hD (show x+h ≤ S+1 by linarith)
  have h₁ := mul_le_mul_of_nonneg_left (fund_growth s he hx hη hs hs' f)
    (zero_le_one.trans ha)
  have h₂ := mul_le_mul_of_nonneg_right (allowance_step hc (zero_le_one.trans hD)
    hS.le s.step hh) (fund_pos s E f hη x).le
  unfold account
  rw [mean_plus _ _ (fun J => allowance A' D S (x+h) * fund E f d η J (x+h))
      (fun J => C * track d early t J (S-(x+h))),
    mean_scale _ _ _ (fun J => fund E f d η J (x+h)),
    mean_scale _ _ _ (fun J => track d early t J (S-(x+h))),early_step s.toStage S x t]
  unfold A' h at *
  linarith

def exposureBill (d : ℕ) (E : Finset (A × A)) (q : A → ℕ) (f : A ↪ V)
    (W B : ℝ → ℝ) (G : Graph V) (x : ℝ) :=
  B x * reward d E q f G - W x * inlet d E q f G x

omit [Fintype A] in
lemma terminal_diff (s : Bulk d i m G) (E : Finset (A × A)) (q : A → ℕ) (f : A ↪ V)
    {a b : ℝ} (hh : |a-b| ≤ c) :
    |a * reward d E q f G - b * reward d E q f G| ≤ c * boost E f G := by
  rw [← sub_mul,abs_mul,abs_of_nonneg (reward_nonneg _ _ _ _ _)]
  exact mul_le_mul hh (reward_le s (Subset.refl _) _ _) (reward_nonneg _ _ _ _ _)
    ((abs_nonneg _).trans hh)

omit [Fintype A] in
lemma terminal_diff' (E : Finset (A × A)) (q : A → ℕ) (f : A ↪ V) (d : ℕ) (G : Graph V)
    {a b : ℝ} (hh : |a-b| ≤ c) :
    |a * reward d E q f G - b * reward d E q f G| ≤ c * (sizeR V ^ (#E)) := by
  rw [← sub_mul,abs_mul,abs_of_nonneg (reward_nonneg _ _ _ _ _)]
  refine mul_le_mul hh ?_ (reward_nonneg _ _ _ _ _) ((abs_nonneg _).trans hh)
  by_cases h : contains d E q f G
  · exact (reward_of h).le
  rw [reward_neg h]; unfold sizeR; positivity

lemma account_end (s : Bulk d i m G) (E : Finset (A × A)) (q : A → ℕ) (f : A ↪ V)
    (hS : S ≤ x) (hx : x ≤ S+δ) (hη : 0 < η) (hD : 1 ≤ D)
    (hw : Modulus (#(charged q)) S η δ W B) (hS' : 0 ≤ S)
    (hC : 0 ≤ C) (t : ℕ) :
    |W S * reward d E q f G - W x * reward d E q f G| ≤
      account d m S η D C E f t G x := by
  have hh := hw.change S (x-S) hS' le_rfl (sub_nonneg.mpr hS) (by linarith)
  rw [add_sub_cancel,abs_sub_comm] at hh
  have hb := allowance_large (fundGrowth_nonneg d s.posM.le (#E))
    hD (show x ≤ S+1 by linarith [hw.small])
  refine (terminal_diff s E q f hh).trans (le_trans ?_ (le_add_of_nonneg_right
    (mul_nonneg hC (early_charge _ _ _ _ _))))
  refine le_trans ?_ (le_mul_of_one_le_left (fund_pos s _ _ hη _).le hb)
  rw [fund,mul_comm η]
  exact mul_le_mul_of_nonneg_left (weight_le hη _ _ _) (boost_pos s _ _).le

omit [Fintype A] in
lemma account_start (s : Bulk d i m G) (E : Finset (A × A)) (q : A → ℕ) (f : A ↪ V)
    (hx : 0 ≤ x) (hS : x < S) (hη : 0 < η) (hD : 1 ≤ D)
    (hC : ∀ z, 0 ≤ z → z ≤ S → |W z| ≤ C) :
    |W S * reward d E q f G - W x * reward d E q f G| ≤
      account d m S η D (2*C*sizeR V^(#E)) E f 0 G x := by
  have hh : |W S - W x| ≤ 2*C :=
    (abs_sub _ _).trans (by linarith [hC x hx hS.le,hC S (hx.trans hS.le) le_rfl])
  have hb := allowance_large (fundGrowth_nonneg d s.posM.le (#E))
    hD (show x ≤ S+1 by linarith)
  rw [account,track,early,ite_eq_left (sub_nonneg.mpr hS.le),mul_one]
  exact (terminal_diff' E q f d G hh).trans (le_add_of_nonneg_left
    (mul_nonneg (zero_le_one.trans hb) (fund_pos s _ _ hη _).le))

lemma weighted_travel (s : Stage d (M+t) G) (hM : 100*d^2 ≤ M)
    (hk : 1 ≤ k) (hn : Fintype.card V ≤ k*M) (hδ : window d k ≤ δ*sizeR V)
    (he : oriented E) (q : A → ℕ) (f : A ↪ V)
    (hS : 0 ≤ S) (hx : 0 ≤ x) (hx' : x ≤ S+δ) (hη : 0 < η)
    (hw : Modulus (#(charged q)) S η δ W B)
    (hC : ∀ z, 0 ≤ z → z ≤ S → |W z| ≤ C) :
    |travel d S (fun J => W S * reward d E q f J) (exposureBill d E q f W B) t G x -
       W x * reward d E q f G| ≤
      account d (window d k) S η (testError d (window d k) (sizeR A) (#E) S C)
        (2*C*sizeR V^(#E)) E f t G x := by
  have hC' := (abs_nonneg _).trans (hC 0 le_rfl hS)
  have hbig := testError_one d (zero_le_one.trans (window_one s.degree hk))
    (show 0 ≤ sizeR A by unfold sizeR; positivity) (Nat.cast_nonneg (#E)) S hC'
  have hv : 0 ≤ sizeR V := by unfold sizeR; positivity
  induction t generalizing G x
  all_goals
    have hb := bulk_stage s hk (hn.trans (Nat.mul_le_mul_left k (Nat.le_add_right _ _)))
    by_cases hxy : S ≤ x
    · rw [travel_end _ _ _ _ _ hxy]
      exact account_end hb E q f hxy hx' hη hbig hw hS (by positivity) _
    have hz := lt_of_not_ge hxy
  · exact account_start hb E q f hx hz hη hbig hC
  · rename_i t ih
    have hs := hb.step_small_of hδ
    rw [travel,ite_eq_right hxy]
    refine le_trans ?_ (account_advance hb he f hx hz hη (hs.trans hw.scale)
      (hs.trans hw.square) hbig t _)
    refine compare_next s
      (Y:=fun J => W (x+stepSize d G) * reward d E q f J) ?_ ?_
    · rw [exposureBill,show
        stepSize d G * (B x * reward d E q f G - W x * inlet d E q f G x) +
          mean d G (fun J => W (x+stepSize d G) * reward d E q f J) -
          W x * reward d E q f G =
        stepSize d G * B x * reward d E q f G +
          mean d G (fun J => W (x+stepSize d G) * reward d E q f J) -
          W x * reward d E q f G - stepSize d G * W x * inlet d E q f G x by ring]
      exact weighted_step hb he q f hx hz.le hη hs hw (hC x hx hz.le)
    intro u v hp
    exact ih (s.next (hM.trans (Nat.le_add_right _ _)) hp)
      (add_nonneg hx hb.step.le) (add_le_add hz.le hs)

end LastCycles
