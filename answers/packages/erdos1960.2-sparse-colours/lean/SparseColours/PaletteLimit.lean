module

public import SparseColours.Greedy

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {n a m q : ℕ} [NeZero q] {c d x : ℝ}
open Real (sqrt)

open Filter Topology

lemma iid_anti (q : ℕ) [NeZero q] (n r : ℕ) (hn : 2 ≤ n) :
    Antitone (iidGood q n r) := by
  have := pair_nonempty (V:=Fin n) (by simpa)
  apply antitone_nat_of_succ_le
  intro i
  unfold iidGood
  rw [draws_succ]
  apply draws_le
  intro y
  exact (avg_le (g:=fun _ => feasible q r y)
    (fun e => feasible_anti q r (Multiset.le_cons_self y e))).trans_eq (avg_const _)

lemma sparse_limit (hq : 3 ≤ q) (hc : 0 < c) (h : c < threshold q 0) :
    ∃ a, sparseEnough q c a := by
  have hh := (iid_sides q hq (budget_limit hc.le)).1 h
  obtain ⟨a,ha⟩ := eventually_atTop.1 (hh.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1))
  refine ⟨a+2,?_⟩
  intro n m hn hm
  exact (ha _ (show a ≤ n by omega)).le.trans (iid_anti q n 0 (by omega) (Nat.le_floor hm))

lemma price_expression (a m : ℕ) (hc : 0 < c) (hn : 2 ≤ n) :
    (((a:ℝ)/n - 1/n)*(m/(n:ℝ))) / (2*c*(1-1/n)) = price a c n * m := by
  have h₀ : 0 < (n:ℝ)-1 := by
    have ht : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  rw [← sub_div,price,one_sub_div (by positivity)]
  field_simp

lemma price_limit (hc : 0 < c) (hd : 0 ≤ d) (hx : 0 ≤ x) :
    Tendsto (fun n => price (budget x n) c n * budget d n) atTop (𝓝 (x*d/(2*c))) := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop 1
  have ha := (((budget_limit hx).sub ht).mul (budget_limit hd)).div
    (((tendsto_const_nhds (x:=(1:ℝ))).sub ht).const_mul (2*c)) (by simp; positivity)
  rw [sub_zero,sub_zero,mul_one] at ha
  exact ha.congr' ((eventually_ge_atTop 2).mono fun n hn => price_expression _ _ hc hn)

lemma large_budget (hx : 0 < x) (a : ℕ) : ∀ᶠ n : ℕ in atTop, a ≤ budget x n := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hx
  exact (ht.eventually (eventually_ge_atTop (a:ℝ))).mono fun n hn => Nat.le_floor hn

lemma palette_step (hq : 2 ≤ q) (hc : 0 < c) (h : sparseEnough q c a)
    (hx : 0 < x) (hx' : x ≤ 1) (hd : 0 ≤ d) (h₁ : d < (c+1)*x) (h₂ : x*d < c) :
    d ≤ threshold (q+1) 0 := by
  by_contra! hh
  have hv := (iid_sides (q+1) (by omega) (budget_limit hd)).2 hh
  have ht := (tendsto_const_nhds (x:=(1:ℝ)/2)).sub (price_limit hc hd hx.le)
  have he : (1:ℝ)/2 - x*d/(2*c) ≤ 0 := by
    refine le_of_tendsto_of_tendsto ht hv ?_
    have hl := (budget_limit hd).eventually_lt ((budget_limit hx.le).const_mul (c+1)) h₁
    filter_upwards [hl,large_budget hx (a+2),eventually_ge_atTop 1] with n hm hn hp
    have hs : sparseEnough q c (budget x n) := fun l k h' => h _ _ (by omega)
    have ha : budget x n ≤ n :=
      Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) hx')
    apply greedy_bound hs hc (by omega) ha
    rw [← mul_div_assoc] at hm
    exact ((div_lt_div_iff_of_pos_right (by positivity : 0 < (n:ℝ))).mp hm).le
  have ht' : x*d/(2*c) < 1/2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith


lemma palette_from (hq : 2 ≤ q) (hc : 0 < c) (h : sparseEnough q c a) :
    sqrt (c*(c+1)) ≤ threshold (q+1) 0 := by
  let z := sqrt (c*(c+1))
  let t := z/(c+1)
  have hz : 0 < z := by unfold z; positivity
  have he : z^2 = c*(c+1) := Real.sq_sqrt (by positivity)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < c+1)).mpr
    rw [one_mul]
    exact le_of_sq_le_sq (by nlinarith) (by positivity)
  have hh : (c+1)*t = z := mul_div_cancel₀ _ (by positivity)
  apply le_of_forall_lt_imp_le_of_dense
  intro d hd
  rcases le_total d 0 with hd'|hd'
  · exact hd'.trans (threshold_nn (by omega) le_rfl)
  apply palette_step hq hc h ht ht' hd' (by rw [hh]; exact hd)
  have hs : t*z = c := by
    unfold t
    rw [div_mul_eq_mul_div,← sq,he,mul_div_cancel_right₀ _ (by positivity)]
  exact (mul_lt_mul_of_pos_left hd ht).trans_eq hs

lemma three_colours : sqrt 5 / 4 ≤ threshold 3 0 := by
  have hh : sparseEnough 2 (1/4) 2 := by
    intro n m hn hm
    apply bipartite_start (by simpa)
    rw [Fintype.card_fin]
    exact_mod_cast (show 4*(m:ℝ) ≤ n by linarith only [hm])
  have he := palette_from le_rfl (by norm_num) hh
  refine le_trans ?_ he
  rw [Real.le_sqrt (by positivity) (by norm_num),div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

lemma palette_successor (hq : 3 ≤ q) :
    sqrt (threshold q 0 * (threshold q 0 + 1)) ≤ threshold (q+1) 0 := by
  have ht := threshold_nn hq (s:=0) le_rfl
  rcases ht.eq_or_lt with he|he
  · rw [← he,zero_mul,Real.sqrt_zero]
    exact threshold_nn (by omega) le_rfl
  have hu : Tendsto (fun c : ℝ => c) (𝓝[<] threshold q 0) (𝓝 (threshold q 0)) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  apply le_of_tendsto (hu.mul (hu.add_const 1)).sqrt
  filter_upwards [hu.eventually_const_lt he,self_mem_nhdsWithin] with c hc hd
  obtain ⟨a,ha⟩ := sparse_limit hq hc hd
  exact palette_from (by omega) hc ha

theorem palette_bound :
    Real.sqrt 5 / 4 ≤ threshold 3 0 ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      Real.sqrt (threshold q 0 * (threshold q 0 + 1)) ≤ threshold (q+1) 0 :=
  ⟨three_colours,fun _ _ hq => palette_successor hq⟩


lemma palette_increment (hq : 3 ≤ q) (h : 1/2 < threshold q 0) :
    threshold q 0 + 1/3 ≤ threshold (q+1) 0 :=
  le_trans (Real.le_sqrt_of_sq_le (by nlinarith only [h])) (palette_successor hq)

lemma palette_growth (q : ℕ) (hq : 3 ≤ q) : ∀ [NeZero q],
    1/2 + ((q:ℝ)-3)/3 < threshold q 0 := by
  induction q,hq using Nat.le_induction with
  | base =>
    intro _
    have h : (2:ℝ) < sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    norm_num
    linarith only [h,three_colours]
  | succ q hq ih =>
    intro _
    let hz : NeZero q := ⟨by omega⟩
    specialize @ih hz
    have hh : (3:ℝ) ≤ q := by exact_mod_cast hq
    have he := palette_increment hq (by linarith only [hh,ih])
    rw [Nat.cast_succ]
    linarith only [he,ih]

lemma initial_gap (hq : 3 ≤ q) : 1/2 < threshold q 0 := by
  have hh : (3:ℝ) ≤ q := by exact_mod_cast hq
  linarith only [hh,palette_growth q hq]

theorem palette_separation :
    (∀ (q : ℕ) [NeZero q], 3 ≤ q → threshold q 0 < threshold (q+1) 0) ∧
    Tendsto (fun q : ℕ => threshold (q+1) 0) atTop atTop := by
  constructor
  · intro q _ hq
    linarith only [palette_increment hq (initial_gap hq)]
  apply tendsto_atTop.mpr
  intro d
  filter_upwards [eventually_ge_atTop 2,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (3*d+3))]
    with q hq hh
  have h := palette_growth (q+1) (by omega)
  rw [Nat.cast_succ] at h
  change 3*d+3 ≤ (q:ℝ) at hh
  linarith only [hh,h]

theorem threshold_location (q : ℕ) [NeZero q] (hq : 3 ≤ q) {s : ℝ} (hs : 0 ≤ s) :
    1/2 < threshold q s ∧
    (∀ r : ℕ → ℕ, Tendsto (fun n => (r n:ℝ) / n) atTop (𝓝 s) →
      Tendsto (fun n => meanAt q n (r n) / n) atTop (𝓝 (threshold q s))) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      meanAt q n ⌊s*n⌋₊ ≤ threshold q s * n + C * Real.sqrt n + 1 := by
  obtain ⟨R,hR⟩ := exists_nat_ge s
  obtain ⟨C,hC,hh⟩ := uniform_upper hq R
  refine ⟨?_,fun r hr => mean_location hq hs hr, C,hC,hh s hs hR⟩
  obtain ⟨D,_,hd⟩ := budget_curve q hq R
  linarith only [hs,(hd 0 s le_rfl hs hR).1,initial_gap hq]

end SparseColours.Occ
