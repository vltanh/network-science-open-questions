module

public import SparseColours.OddCycle

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {m : ℕ → ℕ} {c b : ℝ} {l n : ℕ}

open Filter Topology

lemma cycles_mass (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 c))
    (hc : 1/2 < c) (hb : 0 < b) (hb' : b < 2*c) (l : ℕ) :
    ∀ᶠ n in atTop, 2*l ≤ m n ∧ b^l ≤ polygonMean (Fin n) (m n) l := by
  have hv := tendsto_natCast_atTop_atTop (R:=ℝ)
  have ht := ((tendsto_const_nhds (x:=(1:ℝ))).sub
    (hv.const_div_atTop (l:ℝ))).const_mul 2
  have hh := ht.mul (hm.sub (hv.const_div_atTop (l:ℝ)))
  rw [sub_zero,sub_zero,mul_one] at hh
  have he := (hv.const_div_atTop (↑(2*l):ℝ)).eventually_lt hm (show 0 < c by linarith)
  filter_upwards [hh.eventually_const_lt hb',he,eventually_ge_atTop 2,eventually_ge_atTop l]
    with n h h' hn hl
  have h₁ : 2*l ≤ m n := by
    exact_mod_cast ((div_lt_div_iff_of_pos_right (by positivity : 0 < (n:ℝ))).mp h').le
  exact ⟨h₁,(pow_le_pow_left₀ hb.le h.le l).trans (large_mean l hn hl (by omega))⟩

lemma long_odd (hb : 1 < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, 3 ≤ l ∧ Odd l ∧ ((l:ℝ)^2+1)/b^l < ε := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 2 hb).add
    (tendsto_pow_const_div_const_pow_of_one_lt 0 hb)
  simp only [pow_zero,zero_add,← add_div] at ht
  obtain ⟨k,hk⟩ := eventually_atTop.mp (ht.eventually_lt_const hε)
  exact ⟨2*(k+1)+1,by omega,⟨k+1,rfl⟩,hk _ (by omega)⟩

lemma eventual_capacity (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, m n ≤ n.choose 2 := by
  obtain ⟨Γ,hΓ⟩ := exists_nat_gt c
  filter_upwards [eventually_budget hm hΓ,eventually_ge_atTop (2*Γ+2)] with _ h hn
  exact h.trans (many_edges hn).le

lemma upper_pair_rate {Γ j : ℕ} (hn : 2 ≤ n) (hj : j ≤ Γ*n) :
    j / (lengthAll (Fin n):ℝ) ≤ (4*Γ+1) / Fintype.card (Fin n) := by
  have hh : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : 0 < (n:ℝ)-1 := by linarith
  have hp : (j:ℝ) ≤ Γ*(n:ℝ) := by exact_mod_cast hj
  rw [lengthAll,Fintype.card_fin,Nat.cast_choose_two]
  field_simp
  linarith only [hp,hh,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) Γ)]

lemma odd_iid (hc : 1/2 < c) (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => iidGood 2 n 0 (m n)) atTop (𝓝 0) := by
  obtain ⟨b,hb,hb'⟩ := exists_between (show 1 < 2*c by linarith)
  have hp : 0 < b := by linarith
  obtain ⟨Γ,hΓ⟩ := exists_nat_gt c
  let C : ℝ := 4*Γ+1
  have hC : 1 ≤ C := le_add_of_nonneg_left (by positivity)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨l,hl,ho,h⟩ := long_odd hb hε
  have hl' : NeZero l := ⟨by omega⟩
  have hs := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (2^l*overlapCap l C))
  filter_upwards [hs,eventually_budget hm hΓ,cycles_mass hm hc hp hb' l,eventually_ge_atTop 2]
    with n hn hn' he hv
  let M := polygonMean (Fin n) (m n) l
  have hM : 0 < M := lt_of_lt_of_le (by positivity) he.2
  have ha := odd_count_bound hl ho (V:=Fin n) (by simpa) he.1 hC
    (upper_pair_rate hv hn') (by rw [Fintype.card_fin]; exact hn)
  have hy := iid_good_nn (q:=2) (r:=0) n (m n)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hy]
  refine lt_of_le_of_lt ?_ h
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_right he.2 hy) ?_
  apply le_of_mul_le_mul_left _ hM
  rw [← mul_assoc,← sq]
  exact ha

theorem odd_obstruction {m : ℕ → ℕ} {c : ℝ} (hc : 1/2 < c)
    (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => failureProb (Fin n) 2 0 (m n)) atTop (𝓝 1) := by
  obtain ⟨Γ,hΓ⟩ := exists_nat_gt c
  have hp := (odd_iid hc hm).const_mul (penalty Γ)
  rw [mul_zero] at hp
  have he := (tendsto_const_nhds (x:=(1:ℝ))).sub hp
  rw [sub_zero] at he
  refine Tendsto.squeeze' he tendsto_const_nhds ?_
    (.of_forall fun n => (failure_bounds _ _ _ _).2)
  filter_upwards [eventually_budget hm hΓ,eventual_capacity hm,eventually_ge_atTop 2]
    with n hn hh hn'
  have ht : m n ≤ lengthAll (Fin n) := by simpa [lengthAll]
  rw [failure_formula 2 0 ht]
  apply sub_le_sub_left
  have h := fresh_avg (V:=Fin n) (Γ:=Γ) (L:=m n) (by simpa) (by simpa) ht
    (f:=fun ω => feasible 2 0 (lastGraph 0 ω)) (fun _ => feasible_nonneg 2 0 _)
  rwa [last_avg] at h

end SparseColours.Occ
