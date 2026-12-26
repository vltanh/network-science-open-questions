module

public import PercolationEndpoint.Cycles
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

open Finset Filter Topology

namespace PercolationEndpoint

/-- A single strict block estimate implies convergence of the entire series. -/
theorem strict_block {f : ℕ → ℝ} (hn : ∀ n, 0 ≤ f n)
    (hm : ∀ i j, f (i+j) ≤ f i * f j) {N : ℕ} (hN : 0 < N) (hb : f N < 1) :
    Summable f := by
  have : NeZero N := ⟨hN.ne'⟩
  let e := (Equiv.prodComm (Fin N) ℕ).trans (Nat.divModEquiv N).symm
  have he : ∀ i k, e (i,k) = k*N + i.val := by
    intro i k
    exact Nat.divModEquiv_symm_apply N (k, i)
  rw [← e.summable_iff, summable_prod_of_nonneg (f := f ∘ e) (fun p ↦ hn (e p))]
  refine ⟨fun i ↦ ?_, (hasSum_fintype _).summable⟩
  refine Summable.of_nonneg_of_le (fun k ↦ hn _) ?_
    ((summable_geometric_of_lt_one (hn N) hb).mul_left (f i.val))
  intro k
  simp only [Function.comp_apply, he]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, add_right_comm, pow_succ, ← mul_assoc]
    exact (hm _ _).trans (mul_le_mul_of_nonneg_right ih (hn N))

lemma shift_right {r c : ℝ} {N : ℕ} (hr : r < 1) (h : r^N * c < 1) :
    ∃ s, r < s ∧ s < 1 ∧ s^N * c < 1 := by
  have H : ∀ᶠ s : ℝ in 𝓝 r, s < 1 ∧ s^N * c < 1 :=
    (tendsto_id.eventually_lt_const hr).and
      (((tendsto_id.pow N).mul tendsto_const_nhds).eventually_lt_const h)
  exact ((show ∀ᶠ s in 𝓝[>] r, r < s from self_mem_nhdsWithin).and
    (H.filter_mono nhdsWithin_le_nhds)).exists

lemma interpolate_radii {r s : ℝ} {k : ℕ} (hr : 0 < r) (h1 : r < 1)
    (hs : r < s) (hk : 0 < k) :
    ∃ u t, (0 < u ∧ u < r) ∧ (r < t ∧ t < 1) ∧ t^k ≤ s*u^(k-1) := by
  have start : r^k < s*r^(k-1) := by
    calc
      _ = r*r^(k-1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
      _ < _ := mul_lt_mul_of_pos_right hs (by positivity)
  have h : ∀ᶠ u : ℝ in 𝓝 r, 0 < u ∧ r^k < s*u^(k-1) :=
    (tendsto_id.eventually_const_lt hr).and
      ((tendsto_const_nhds.mul (tendsto_id.pow (k-1))).eventually_const_lt start)
  obtain ⟨u, hu, hu0, hus⟩ :=
    ((show ∀ᶠ u in 𝓝[<] r, u < r from self_mem_nhdsWithin).and
      (h.filter_mono nhdsWithin_le_nhds)).exists
  have h' : ∀ᶠ t : ℝ in 𝓝 r, t < 1 ∧ t^k < s*u^(k-1) :=
    (tendsto_id.eventually_lt_const h1).and ((tendsto_id.pow k).eventually_lt_const hus)
  obtain ⟨t, ht, ht1, htu⟩ :=
    ((show ∀ᶠ t in 𝓝[>] r, r < t from self_mem_nhdsWithin).and
      (h'.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨u, t, ⟨hu0, hu⟩, ⟨ht, ht1⟩, htu.le⟩

/-- The discounted series converges strictly beyond r when the bridge-only
walk count has a strict block at r. -/
theorem growth_gap {C : ℝ → ℕ → ℝ} {r a : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (rep : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ n, ∃ l : ℕ, ∃ b : Fin l → ℕ,
      C z n = ∑ i, z^(b i) ∧
        ∀ y ∈ Set.Icc (0 : ℝ) 1, ∑ i, y^(b i) ≤ C y n)
    (sub : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ i j, C z (i+j) ≤ C z i * C z j)
    (base : ∀ u ∈ Set.Ioo (0 : ℝ) r, Summable fun n ↦ u^n * C 1 n)
    {N : ℕ} (hN : 0 < N) (zero : r^N * C 0 N < 1)
    (cont : ContinuousAt (fun z ↦ C z N) 0) :
    ∃ t ∈ Set.Ioo r 1, Summable fun n ↦ t^n * C a n := by
  have cn : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ n, 0 ≤ C z n := by
    intro z hz n
    obtain ⟨l,b,hb,_⟩ := rep z hz n
    rw [hb]
    exact sum_nonneg fun i _ ↦ pow_nonneg hz.1 _
  have lim := cont.tendsto.comp (tendsto_pow_atTop_nhds_zero_of_lt_one ha.1 ha.2)
  have small : ∀ᶠ k : ℕ in atTop, r^N*C (a^k) N < 1 :=
    (tendsto_const_nhds.mul lim).eventually_lt_const zero
  obtain ⟨k,hk,hsmall⟩ := ((eventually_gt_atTop 0).and small).exists
  obtain ⟨s, hrs, _, hs⟩ := shift_right hr.2 hsmall
  have hs0 := hr.1.trans hrs
  have hak : a^k ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg ha.1 _, pow_le_one₀ ha.1 ha.2.le⟩
  have conv : Summable fun n ↦ s^n*C (a^k) n := by
    refine strict_block (fun n ↦ mul_nonneg (pow_nonneg hs0.le _) (cn _ hak n)) ?_ hN hs
    intro i j
    rw [pow_add, mul_mul_mul_comm (s^i) (C (a^k) i)]
    exact mul_le_mul_of_nonneg_left (sub _ hak i j) (by positivity)
  obtain ⟨u,t,hu,ht,htu⟩ := interpolate_radii hr.1 hr.2 hrs hk
  have ht0 := hr.1.trans ht.1
  have ha' : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.1, ha.2.le⟩
  refine ⟨t, ht, Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (pow_nonneg ht0.le _) (cn _ ha' n)) ?_ (conv.add (base _ hu))⟩
  intro n
  obtain ⟨l,b,hb,hmax⟩ := rep a ha' n
  change t^n * C a n ≤ s^n * C (a^k) n + u^n * C 1 n
  have cap := hmax 1 ⟨zero_le_one,le_rfl⟩
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (hmax _ hak) (pow_nonneg hs0.le n))
    (mul_le_mul_of_nonneg_left cap (pow_nonneg hu.1.le n)))
  rw [hb, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ by
    simpa using interpolation ha.1 ht0.le hs0.le hu.1.le hk htu n (b i)

end PercolationEndpoint
