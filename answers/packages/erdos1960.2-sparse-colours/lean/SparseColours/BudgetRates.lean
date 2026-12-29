module

public import SparseColours.TransferMean

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {n r w Γ R q : ℕ} [NeZero q] {s : ℝ}
open Real (sqrt exp)

open Filter Topology

lemma budget_limit (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => (budget s n:ℝ) / n) atTop (𝓝 s) := by
  refine limit_close tendsto_const_nhds
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop 1) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : 0 < (n:ℝ) := by positivity
  have hh : (budget s n:ℝ) ≤ s*n := Nat.floor_le (by positivity)
  have ht : s*n < (budget s n:ℝ)+1 := Nat.lt_floor_add_one _
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    exact (div_le_iff₀ hp).mpr hh |>.trans (le_add_of_nonneg_right (by positivity))
  · rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hp]
    linarith only [ht]

lemma budget_mono_iid (q : ℕ) [NeZero q] (Γ n : ℕ) (h : r ≤ w) :
    iidMean q Γ n r ≤ iidMean q Γ n w := by
  apply avg_le
  intro ω
  unfold iidHit total
  refine sum_le_sum fun i _ => ?_
  unfold feasible
  split_ifs <;> first | omega | norm_num

lemma budget_path (q : ℕ) [NeZero q] {V : Type} [Fintype V] (h : r ≤ w)
    {L : ℕ} (ω : Fin L → Pair V) :
    let j := opt q (lastGraph 0 ω)
    (min w j:ℕ) - (min r j:ℕ) ≤
      total (feasible q w) 0 ω - total (feasible q r) 0 ω := by
  induction L with
  | zero =>
    have h₀ : opt q (0 : Graph V) = 0 := by
      have h := opt_le q (0 : Graph V) (fun _ => 0)
      simpa [cost] using h
    simp [lastGraph,history,total,h₀,feasible]
  | succ L ih =>
    intro j
    let i := opt q (lastGraph 0 (Fin.init ω))
    have h₁ : i ≤ j := by
      unfold j
      rw [last_snoc]
      exact opt_mono q (Multiset.le_cons_self _ _)
    have h₂ : j ≤ i+1 := by
      unfold j
      rw [last_snoc]
      exact opt_succ q _ _
    have hh := ih (Fin.init ω)
    rw [total_snoc,total_snoc (feasible q r),add_sub_add_comm]
    refine le_trans ?_ (add_le_add hh le_rfl)
    change ((min w j:ℕ):ℝ) - (min r j:ℕ) ≤ ((min w i:ℕ):ℝ) - (min r i:ℕ) +
      ((if j ≤ w then 1 else 0) - if j ≤ r then 1 else 0)
    have h' : min w j + min r i + (if j ≤ r then 1 else 0) ≤
        min w i + min r j + (if j ≤ w then 1 else 0) := by split_ifs <;> omega
    have h'' : (min w j:ℕ) + ((min r i:ℕ):ℝ) + (if j ≤ r then 1 else 0) ≤
        ((min w i:ℕ):ℝ) + (min r j:ℕ) + (if j ≤ w then 1 else 0) := by
      split_ifs at * <;> exact_mod_cast h'
    linarith only [h'']


lemma budget_min (q : ℕ) [NeZero q] (Γ : ℕ) (hn : 2 ≤ n) (h : r ≤ w) :
    ((w:ℝ)-r)*(1 - iidGood q n w (Γ*n)) ≤ iidMean q Γ n w - iidMean q Γ n r := by
  have := pair_nonempty (V:=Fin n) (by simpa)
  unfold iidMean iidHit iidGood
  rw [← last_avg,← avg_sub,← avg_const (A:=Fin (Γ*n) → Pair (Fin n)) 1,← avg_sub,← mul_avg]
  apply avg_le
  intro ω
  refine le_trans ?_ (budget_path q h ω)
  let j := opt q (lastGraph 0 ω)
  change ((w:ℝ)-r)*(1 - if j ≤ w then 1 else 0) ≤ ((min w j:ℕ):ℝ) - (min r j:ℕ)
  split
  · rw [sub_self,mul_zero,sub_nonneg]
    exact_mod_cast min_le_min h le_rfl
  · rename_i hg
    rw [min_eq_left (le_of_not_ge hg),min_eq_left (h.trans (le_of_not_ge hg)),sub_zero,mul_one]

lemma budget_ends (q : ℕ) [NeZero q] (hr : s ≤ R) :
    Tendsto (fun n => iidGood q n (budget s n) (horizon q R*n)) atTop (𝓝 0) := by
  refine Tendsto.squeeze' tendsto_const_nhds
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun _ => iid_good_nn _ _ _ _) ?_
  filter_upwards [eventually_ge_atTop (2*q)] with n hn
  have hh := improbable q (V:=Fin n) (by simpa) (R:=R) (r:=budget s n) (by
    simp only [Fintype.card_fin]; exact budget_le hr _)
  rw [Fintype.card_fin] at hh
  exact hh

lemma upper_scaled {x y C : ℝ} (hn : 2 ≤ n)
    (hh : y-x ≤ C * sqrt (Γ * (n:ℝ)) * (sqrt w - sqrt r)) :
    y/n - x/n ≤ C * sqrt Γ * (sqrt (w/(n:ℝ)) - sqrt (r/(n:ℝ))) := by
  have he : sqrt n > 0 := by positivity
  rw [← sub_div,div_le_iff₀ (by positivity),Real.sqrt_div (by positivity),
    Real.sqrt_div (by positivity),← sub_div,← mul_div_assoc,div_mul_eq_mul_div]
  rw [Real.sqrt_mul (by positivity)] at hh
  rw [show C * sqrt Γ * (sqrt w - sqrt r) * n / sqrt n =
    C * (sqrt Γ * sqrt n) * (sqrt w - sqrt r) by
      field_simp
      rw [Real.sq_sqrt (by positivity)]]
  exact hh

def slopes (q : ℕ) [NeZero q] (Γ : ℕ) (C : ℝ) : Prop :=
  ∀ n r w : ℕ, 2 ≤ n → r ≤ w →
    iidMean q Γ n w/n - iidMean q Γ n r/n ≤ C * (sqrt (w/(n:ℝ)) - sqrt (r/(n:ℝ)))

lemma slope_bound (hq : 3 ≤ q) (Γ : ℕ) : ∃ C : ℝ, 0 < C ∧ slopes q Γ C := by
  obtain ⟨C,hC,hh⟩ := budget_stability Γ
  refine ⟨C*sqrt Γ + 1,by positivity,?_⟩
  intro n r w hn h
  have hh' := hh (V:=Fin n) (by simpa) q hq r w (Γ*n) h (by simp)
  rw [avg_sub,Nat.cast_mul] at hh'
  have ht := upper_scaled hn (Γ:=Γ) hh'
  refine ht.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ?_)
  exact sub_nonneg.mpr (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)))


theorem budget_curve (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ R →
      y-x ≤ threshold q y - threshold q x ∧
      threshold q y - threshold q x ≤ C * (Real.sqrt y - Real.sqrt x) := by
  let Γ := horizon q R
  obtain ⟨C,hC,h⟩ := slope_bound hq Γ
  refine ⟨C,hC,?_⟩
  intro x y hx hxy hy
  have hy₀ := hx.trans hxy
  have hu := ((iid_threshold hq hy₀ hy).1).sub ((iid_threshold hq hx (hxy.trans hy)).1)
  have hm (n : ℕ) : budget x n ≤ budget y n :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hxy (by positivity))
  constructor
  · have hl := ((budget_limit hy₀).sub (budget_limit hx)).mul
      (tendsto_const_nhds (x:=(1:ℝ)) |>.sub (budget_ends q hy))
    rw [sub_zero,mul_one] at hl
    refine le_of_tendsto_of_tendsto hl hu ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    change ((budget y n:ℝ)/n - (budget x n:ℝ)/n) * (1 - iidGood q n (budget y n) (Γ*n)) ≤
      iidMean q Γ n (budget y n) / n - iidMean q Γ n (budget x n) / n
    rw [← sub_div,div_mul_eq_mul_div,← sub_div]
    exact div_le_div_of_nonneg_right (budget_min q Γ hn (hm n)) (by positivity)
  · refine le_of_tendsto_of_tendsto hu
      (((budget_limit hy₀).sqrt.sub (budget_limit hx).sqrt).const_mul C) ?_
    exact (eventually_ge_atTop 2).mono fun n hn => h n _ _ hn (hm n)

lemma abs_slope {C : ℝ} (h : slopes q Γ C) (hn : 2 ≤ n) (r w : ℕ) :
    |iidMean q Γ n w/n - iidMean q Γ n r/n| ≤
      C * |sqrt (w/(n:ℝ)) - sqrt (r/(n:ℝ))| := by
  have hs (a b : ℕ) (hh : a ≤ b) : 0 ≤ sqrt (b/(n:ℝ)) - sqrt (a/(n:ℝ)) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity)))
  have hd (a b : ℕ) (hh : a ≤ b) : 0 ≤ iidMean q Γ n b/n - iidMean q Γ n a/n :=
    sub_nonneg.mpr (div_le_div_of_nonneg_right (budget_mono_iid q Γ n hh) (by positivity))
  rcases le_total r w with hh|hh
  · rw [abs_of_nonneg (hd _ _ hh),abs_of_nonneg (hs _ _ hh)]
    exact h n _ _ hn hh
  · rw [abs_sub_comm,abs_of_nonneg (hd _ _ hh),abs_sub_comm,abs_of_nonneg (hs _ _ hh)]
    exact h n _ _ hn hh

lemma iid_location (hq : 3 ≤ q) (hs : 0 ≤ s) (hR : s ≤ R)
    {r : ℕ → ℕ} (hr : Tendsto (fun n => (r n:ℝ) / n) atTop (𝓝 s)) :
    Tendsto (fun n => iidMean q (horizon q R) n (r n)/n) atTop (𝓝 (threshold q s)) := by
  obtain ⟨C,_,h⟩ := slope_bound hq (horizon q R)
  have he := ((budget_limit hs).sqrt.sub hr.sqrt).abs.const_mul C
  rw [sub_self,abs_zero,mul_zero] at he
  exact limit_close (iid_threshold hq hs hR).1 he
    ((eventually_ge_atTop 2).mono fun n hn => abs_slope h hn (r n) (budget s n))

lemma eventually_budget {r : ℕ → ℕ} (hr : Tendsto (fun n => (r n:ℝ) / n) atTop (𝓝 s))
    (hR : s < R) : ∀ᶠ n : ℕ in atTop, r n ≤ R*n := by
  filter_upwards [hr.eventually_lt_const hR,eventually_ge_atTop 1] with n hh hn
  exact_mod_cast ((div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hh).le

lemma mean_location (hq : 3 ≤ q) (hs : 0 ≤ s)
    {r : ℕ → ℕ} (hr : Tendsto (fun n => (r n:ℝ) / n) atTop (𝓝 s)) :
    Tendsto (fun n => meanAt q n (r n) / n) atTop (𝓝 (threshold q s)) := by
  obtain ⟨R,hR⟩ := exists_nat_gt s
  obtain ⟨D,_,hd⟩ := mean_compare hq R
  refine limit_sqrt (C:=D) (iid_location hq hs hR.le hr) ?_
  filter_upwards [eventually_budget hr hR,eventually_ge_atTop (2*horizon q R+2)] with n hb hn
  exact hd n hn _ hb

end SparseColours.Occ
