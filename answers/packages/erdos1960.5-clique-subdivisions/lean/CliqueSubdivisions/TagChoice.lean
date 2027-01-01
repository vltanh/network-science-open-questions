module

public import CliqueSubdivisions.ArrivalRates
public import CliqueSubdivisions.ArrivalWindow

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Arrival

namespace FirstSeen

variable {m : ℕ} {D : Fin (m+1) → ℕ} {t : Fin (m+1) → ℝ}

/-- Between distinct degrees, the earlier width is negligible on the later scale. -/
private lemma width_order {d e : ℕ} (hd : 4 ≤ d) (he : d < e) :
    Tendsto (fun n : ℕ => width n d / width n e) atTop (𝓝 0) := by
  have h : 1/(e:ℝ) < 1/(d:ℝ) := one_div_lt_one_div_of_lt
    (Nat.cast_pos.mpr (show 0 < d by omega)) (Nat.cast_lt.mpr he)
  have hr := (tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply hr.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [Function.comp_apply, width, width, ← Real.rpow_sub hn']
  congr 1
  ring

private lemma eventually_mono (h : Schedule D t) :
    ∀ᶠ n : ℕ in atTop, Monotone (fun i => edgeProb n (D i) (t i)) := by
  have hp : ∀ i j, ∀ᶠ n : ℕ in atTop,
      i ≤ j → t i * width n (D i) ≤ t j * width n (D j) := by
    intro i j
    by_cases hij : i ≤ j
    · rcases (h.order hij).eq_or_lt with he | hl
      · filter_upwards [eventually_gt_atTop 0] with n hn _
        rw [he]
        exact mul_le_mul_of_nonneg_right (h.sorted i j hij he) (width_pos hn _).le
      have ht := (width_order (h.valid i) hl).const_mul (t i)
      rw [mul_zero] at ht
      filter_upwards [eventually_gt_atTop 0, ht.eventually_lt_const (h.positive j)] with n hn hw _
      rw [← mul_div_assoc] at hw
      exact ((div_lt_iff₀ (width_pos hn _)).mp hw).le
    exact Eventually.of_forall fun _ h => (hij h).elim
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hp i)] with n hn
  intro i j hij
  exact max_le_max_left _ (min_le_min_left _ (div_le_div_of_nonneg_right
    (add_le_add_right (hn i j hij) _) (sq_nonneg _)))

private def levels (D : Fin (m+1) → ℕ) (t : Fin (m+1) → ℝ) (n : ℕ) :=
  let f := fun i => edgeProb n (D i) (t i)
  if Monotone f then f else fun _ => (0:ℝ)

private lemma levels_mono (D : Fin (m+1) → ℕ) (t : Fin (m+1) → ℝ) (n : ℕ) :
    Monotone (levels D t n) := by
  unfold levels
  dsimp only
  split
  · assumption
  exact monotone_const

private lemma levels_range (D : Fin (m+1) → ℕ) (t : Fin (m+1) → ℝ) (n : ℕ) (i : Fin (m+1)) :
    levels D t n i ∈ Set.Icc (0:ℝ) 1 := by
  unfold levels
  split
  · exact edgeProb_mem _ _ _
  exact ⟨le_rfl,zero_le_one⟩

private lemma levels_window (h : Schedule D t) (i : Fin (m+1)) :
    Window (D i) (t i) (fun n => levels D t n i) := by
  refine ⟨fun n => levels_range D t n i, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_mono h, edge_scale _ (h.valid i) _ (h.positive i)] with n hn he
  simpa only [levels, ite_eq_left hn] using he.symm

private def cumulative (p : Fin (m+1) → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => if h : k < m+1 then p ⟨k,h⟩ else 1

private def mass (p : Fin (m+1) → ℝ) (a : Fin (m+2)) :=
  cumulative p (a.val+1) - cumulative p a.val

private def cut (i : Fin (m+1)) (a : Fin (m+2)) : Prop := a.val ≤ i.val

private lemma mass_nonneg (p : Fin (m+1) → ℝ) (hp : Monotone p)
    (hr : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (a : Fin (m+2)) : 0 ≤ mass p a := by
  rw [mass, sub_nonneg]
  rcases a with ⟨k,hk⟩
  cases k with
  | zero =>
    simp only [cumulative, dite_eq_left (Nat.succ_pos m)]
    exact (hr _).1
  | succ k =>
    have h : k < m+1 := by omega
    simp only [cumulative, dite_eq_left h]
    split
    · exact hp (by rw [Fin.le_def]; exact Nat.le_succ _)
    exact (hr _).2

private lemma mass_sum (p : Fin (m+1) → ℝ) : ∑ a, mass p a = 1 := by
  unfold mass
  rw [Fin.sum_univ_eq_sum_range (fun k => cumulative p (k+1) - cumulative p k), sum_range_sub]
  simp [cumulative]

private lemma mass_cut (p : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    prob (mass p) (cut i) = p i := by
  let f (k : ℕ) := cumulative p (k+1) - cumulative p k
  have he : (range (m+2)).filter (fun k => k ≤ i.val) = range (i.val+1) := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  calc
    _ = ∑ a : Fin (m+2), if a.val ≤ i.val then f a.val else 0 := by
      apply sum_congr rfl
      intro a _
      unfold cut mass f
      split_ifs <;> rfl
    _ = ∑ k ∈ range (m+2), if k ≤ i.val then f k else 0 :=
      Fin.sum_univ_eq_sum_range (fun k => if k ≤ i.val then f k else 0) _
    _ = _ := by
      rw [← sum_filter, he, sum_range_sub (cumulative p)]
      simp only [cumulative, dite_eq_left i.isLt, Fin.eta, sub_zero]

end FirstSeen

theorem tag_choice {m : ℕ} (D : Fin (m+1) → ℕ) (t : Fin (m+1) → ℝ)
    (h : Schedule D t) :
    ∃ (w : ℕ → Fin (m+2) → ℝ) (cut : Fin (m+1) → Fin (m+2) → Prop),
      (∀ n, ∑ a, w n a = 1) ∧ (∀ n a, 0 ≤ w n a) ∧
      (∀ i j, i ≤ j → ∀ a, cut i a → cut j a) ∧
      (∀ i, Window (D i) (t i) (fun n => prob (w n) (cut i))) := by
  refine ⟨fun n => FirstSeen.mass (FirstSeen.levels D t n), FirstSeen.cut,
    fun _ => FirstSeen.mass_sum _, fun n => FirstSeen.mass_nonneg _
      (FirstSeen.levels_mono D t n) (FirstSeen.levels_range D t n), ?_, ?_⟩
  · exact fun _ _ hij _ ha => le_trans ha (Fin.le_def.mp hij)
  intro i
  simp_rw [FirstSeen.mass_cut]
  exact FirstSeen.levels_window h i

end Arrival
end CliqueSubdivisions
