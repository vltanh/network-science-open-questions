module

public import SparseColours.BudgetRates

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {n m r R q Γ : ℕ} [NeZero q] {s c C y : ℝ}
open Real (sqrt exp)

open Filter Topology

structure CrossLaw (y C : ℝ) (n : ℕ) (P : ℕ → ℝ) : Prop where
  prob : ∀ m : ℕ, 0 ≤ P m ∧ P m ≤ 1
  below : ∀ m : ℕ, (m:ℝ) ≤ y → (y-m)^2 * P m ≤ C*n
  above : ∀ m : ℕ, y ≤ m → (m-y)^2 * (1 - P m) ≤ C*n

lemma cross_law {I : Type} [Fintype I] [Nonempty I] {X : I → ℝ}
    (h : variance X ≤ C*n) : CrossLaw (avg X) C n (fun m => cdf X m) where
  prob := fun _ => cdf_bounds _ _
  below := fun _ hm => (cdf_left X hm).trans h
  above := fun _ hm => (cdf_right X hm).trans h

lemma simple_law {V : Type} [Fintype V] (q : ℕ) [NeZero q] (r : ℕ)
    (h : variance (fun ω : Fresh V ((Fintype.card V).choose 2) =>
      total (feasible q r) 0 ω.val) ≤ C*n) :
    CrossLaw (simpleMean V q r (lengthAll V)) C n (failureProb V q r) := by
  have := Fintype.card_pos_iff.mp (fresh_pos (V:=V) le_rfl)
  exact cross_law h

lemma failure_bounds (V : Type) [Fintype V] (q : ℕ) [NeZero q] (r m : ℕ) :
    0 ≤ failureProb V q r m ∧ failureProb V q r m ≤ 1 := by
  have := Fintype.card_pos_iff.mp (fresh_pos (V:=V) le_rfl)
  exact cdf_bounds (fullHit (V:=V) q r) m

lemma cross_limit (hq : 3 ≤ q) {r : ℕ → ℕ}
    (hr : Tendsto (fun n => (r n:ℝ) / n) atTop (𝓝 s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      CrossLaw (meanAt q n (r n)) C n (failureProb (Fin n) q (r n)) := by
  obtain ⟨R,hR⟩ := exists_nat_gt s
  obtain ⟨D,hD,h⟩ := simple_variance q hq R
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_budget hr hR,eventually_ge_atTop 2] with n hb hn
  rw [mean_full]
  exact simple_law q _ ((h (V:=Fin n) (by simpa) _ (by simpa using hb)).trans_eq
    (by rw [Fintype.card_fin]))

lemma cross_zero {P A B : ℕ → ℝ} {a b : ℝ} (ha : Tendsto A atTop (𝓝 a))
    (hb : Tendsto B atTop (𝓝 b)) (hab : b < a)
    (h : ∀ᶠ n in atTop, 0 ≤ P n ∧
      (B n ≤ A n → (A n - B n)^2 * P n ≤ C/n)) :
    Tendsto P atTop (𝓝 0) := by
  have hc := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop C
  have he := hc.div ((ha.sub hb).pow 2) (pow_ne_zero _ (sub_ne_zero.mpr hab.ne'))
  rw [zero_div] at he
  apply Tendsto.squeeze' tendsto_const_nhds he (h.mono fun _ hh => hh.1)
  filter_upwards [h,hb.eventually_lt ha hab] with n hh ht
  apply (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr ht))).mpr
  rw [mul_comm]
  exact hh.2 ht.le

lemma cross_normalize {a b p : ℝ} (hn : 0 < n) (h : (a-b)^2*p ≤ C*n) :
    (a/n-b/n)^2*p ≤ C/n := by
  have hp : (0:ℝ) < n := by positivity
  rw [← sub_div,div_pow,div_mul_eq_mul_div]
  field_simp
  rwa [mul_comm (n:ℝ)]


lemma crossing_both {P : ℕ → ℕ → ℝ} {X : ℕ → ℝ} {m : ℕ → ℕ} {a : ℝ}
    (hv : ∀ᶠ n in atTop, CrossLaw (X n) C n (P n))
    (hx : Tendsto (fun n : ℕ => X n/n) atTop (𝓝 a))
    (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 c)) :
    (c < a → Tendsto (fun n => P n (m n)) atTop (𝓝 0)) ∧
    (a < c → Tendsto (fun n => 1 - P n (m n)) atTop (𝓝 0)) := by
  constructor
  · intro h
    refine cross_zero (C:=C) hx hm h ?_
    filter_upwards [hv,eventually_ge_atTop 1] with n hn hp
    refine ⟨(hn.prob _).1,fun ht => cross_normalize hp (hn.below _ ?_)⟩
    exact (div_le_div_iff_of_pos_right (by positivity : 0 < (n:ℝ))).mp ht
  · intro h
    refine cross_zero (C:=C) hm hx h ?_
    filter_upwards [hv,eventually_ge_atTop 1] with n hn hp
    refine ⟨sub_nonneg.mpr (hn.prob _).2,fun ht => cross_normalize hp (hn.above _ ?_)⟩
    exact (div_le_div_iff_of_pos_right (by positivity : 0 < (n:ℝ))).mp ht

lemma one_sub_zero {P : ℕ → ℝ} (h : Tendsto (fun n => 1 - P n) atTop (𝓝 0)) :
    Tendsto P atTop (𝓝 1) := by
  simpa only [sub_zero,sub_sub_cancel] using (tendsto_const_nhds (x:=(1:ℝ))).sub h

theorem failure_sides (q : ℕ) [NeZero q] (hq : 3 ≤ q) {s c : ℝ} (hs : 0 ≤ s)
    {m r : ℕ → ℕ} (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 c))
    (hr : Tendsto (fun n => (r n:ℝ) / n) atTop (𝓝 s)) :
    (c < threshold q s →
      Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 0)) ∧
    (threshold q s < c →
      Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 1)) := by
  obtain ⟨D,_,hd⟩ := cross_limit hq hr
  have ht := crossing_both hd (mean_location hq hs hr) hm
  exact ⟨ht.1,fun h => one_sub_zero (ht.2 h)⟩

lemma iid_sides (q : ℕ) [NeZero q] (hq : 3 ≤ q)
    {m : ℕ → ℕ} (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 c)) :
    (c < threshold q 0 → Tendsto (fun n => iidGood q n 0 (m n)) atTop (𝓝 1)) ∧
    (threshold q 0 < c → Tendsto (fun n => iidGood q n 0 (m n)) atTop (𝓝 0)) := by
  obtain ⟨R,hR⟩ := exists_nat_gt c
  let Γ := horizon q R
  have hR' : R ≤ Γ := by
    have hh : 1 ≤ 4*q := by omega
    unfold Γ horizon
    exact (show R ≤ q+R+1 by omega).trans (Nat.le_mul_of_pos_left _ hh)
  let P := fun n (k : ℕ) => cdf (iidHit q 0 (L:=Γ*n) (n:=n)) k
  obtain ⟨D,_,hd⟩ := capped_variance Γ
  have hv : ∀ᶠ n in atTop, CrossLaw (iidMean q Γ n 0) (D*Γ) n (P n) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have := pair_nonempty (V:=Fin n) (by simpa)
    have hv' := hd (V:=Fin n) (by simpa) q hq 0 (Γ*n) (by simp)
    rw [Nat.cast_mul,← mul_assoc] at hv'
    exact cross_law hv'
  have hx := (iid_threshold hq (s:=0) le_rfl (Nat.cast_nonneg R)).1
  change Tendsto (fun n => iidMean q Γ n (budget 0 n) / n) _ _ at hx
  simp only [budget,zero_mul,Nat.floor_zero] at hx
  have ht := crossing_both hv hx hm
  have he : (fun n => 1 - P n (m n)) =ᶠ[atTop] fun n => iidGood q n 0 (m n) := by
    filter_upwards [eventually_budget hm hR,eventually_ge_atTop 2] with n hb hn
    exact iid_cdf q 0 hn (hb.trans (Nat.mul_le_mul_right n hR'))
  refine ⟨fun h => ?_, fun h => (ht.2 h).congr' he⟩
  have hl := (tendsto_const_nhds (x:=(1:ℝ))).sub (ht.1 h)
  rw [sub_zero] at hl
  exact hl.congr' he

end SparseColours.Occ
