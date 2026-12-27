module

public import DimerLimit.LadderDegree
public import DimerLimit.LadderBlock
public import DimerLimit.LadderOdd
public import DimerLimit.Mean

public section

open Finset

namespace DimerLimit.Ladder

variable {h i x : ℕ} {M : Edges ℕ} {S : Finset ℕ} {a : ℝ}

theorem scaled (ha : 1 ≤ a) (big : 16 * (h : ℝ) ≤ a) {r w : ℝ}
    (p : 0 ≤ r) (lower : r * peak a h ≤ a * w) :
    delta a h * r ≤ w / part (graph h) (activity a h) := by
  have pa := zero_lt_one.trans_le ha
  have hb (e) (_ : e ∈ graph h) := (act_pos pa h e).le
  apply (le_div_iff₀ (part_pos hb)).mpr
  rw [delta,div_mul_eq_mul_div,one_mul,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 2 * a * (2 * h + 1 : ℝ))).mpr
  calc
    _ ≤ r * (2 * (2 * h + 1 : ℝ) * peak a h) :=
      mul_le_mul_of_nonneg_left (count_bound ha big) p
    _ = 2 * (2 * h + 1 : ℝ) * (r * peak a h) := by ring
    _ ≤ 2 * (2 * h + 1 : ℝ) * (a * w) := mul_le_mul_of_nonneg_left lower (by positivity)
    _ = _ := by ring

theorem monomer (ha : 1 ≤ a) (big : 16 * (h : ℝ) ≤ a) (hx : x ∈ block h) :
    delta a h ≤ vacancy (graph h) (activity a h) x := by
  have pa := zero_lt_one.trans_le ha
  obtain ⟨M,opt⟩ := expose a hx
  let E := event (graph h) (fun N => free N x)
  have em : M ∈ E := mem_event.mpr ⟨mem_ensemble.mp opt.feasible,opt.hole⟩
  have pos (N : Edges ℕ) (hn : N ∈ E) : 0 ≤ mass (activity a h) N :=
    wt_nonneg pa (mem_ensemble.mpr (mem_event.mp hn).1)
  have lower := single_le_sum pos em
  rw [opt.weight] at lower
  have z := scaled ha big zero_le_one (mul_le_mul ha lower (peak_pos pa h).le pa.le)
  rwa [mul_one] at z

theorem block_gap (ha : 1 ≤ a) (big : 16 * (h : ℝ) ≤ a) (le : i+1 ≤ h) :
    delta a h * (((#(block (i+1)) : ℝ) - 1) / 2) ≤
      (∑ M ∈ misses h i, mass (activity a h) M) / part (graph h) (activity a h) := by
  have pa := zero_lt_one.trans_le ha
  rw [card_block]
  push_cast
  have c : ((2 * ((i : ℝ)+1) + 1) - 1) / 2 = i+1 := by ring
  rw [c]
  apply scaled ha big (by positivity)
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) i])
    (peak_pos pa h).le) (misses_bound pa le)

theorem witnesses (ha : 1 ≤ a) (big : 16 * (h : ℝ) ≤ a) (sub : S ⊆ block h)
    (odd : #S % 2 = 1) :
    ∃ D ⊆ ensemble (graph h), (∀ M ∈ D, 2 * #(inside M S) + 3 ≤ #S) ∧
      delta a h * (((#S : ℝ) - 1) / 2) ≤
        (∑ M ∈ D, mass (activity a h) M) / part (graph h) (activity a h) := by
  by_cases one : #S = 1
  · refine ⟨∅,empty_subset _,by simp,?_⟩
    simp [one]
  have sz : 1 < #S := by omega
  by_cases nb : ∀ i ≤ h, S ≠ block i
  · obtain ⟨M,hm,w,g⟩ := crossing_gap odd (nonblock a sub sz nb)
    refine ⟨{M},singleton_subset_iff.mpr hm,?_,?_⟩
    · simpa using g
    rw [sum_singleton,w]
    have lo : 1 < (#S : ℝ) := by exact_mod_cast sz
    have hi : (#S : ℝ) ≤ 2 * (h : ℝ) + 1 := by
      have h' := card_le_card sub
      rw [card_block] at h'
      exact_mod_cast h'
    apply scaled ha big (by linarith)
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) h])
      (peak_pos (zero_lt_one.trans_le ha) h).le
  · push Not at nb
    obtain ⟨i,le,rfl⟩ := nb
    cases i with
    | zero => simp at sz
    | succ i =>
      refine ⟨misses h i,fun M hm => mem_ensemble.mpr (mem_event.mp hm).1,?_,block_gap ha big le⟩
      intro M hm
      have c : #(inside M (block (i+1))) = i := (mem_event.mp hm).2
      rw [c,card_block]
      omega

theorem blossom (ha : 1 ≤ a) (big : 16 * (h : ℝ) ≤ a) (sub : S ⊆ block h)
    (odd : #S % 2 = 1) :
    (∑ e ∈ inside (graph h) S, marginal (graph h) (activity a h) e) ≤
      (1 - delta a h) * ((#S : ℝ) - 1) / 2 := by
  obtain ⟨D,sd,g,p⟩ := witnesses ha big sub odd
  have z := odd_excess (pairs h) (fun e _ => (act_pos (zero_lt_one.trans_le ha) h e).le)
    odd D sd g
  linarith only [z,p]

theorem ladder (h : ℕ) (a : ℝ) (ph : 0 < h) (big : 16 * (h : ℝ) ≤ a) :
    Pairs (graph h) ∧
    (∀ e ∈ graph h, e ⊆ block h ∧ 0 < activity a h e) ∧
    (∀ v, #((graph h).filter fun e => v ∈ e) ≤ 3) ∧
    ({0,1} : Finset ℕ) ∈ graph h ∧ activity a h {0,1} = a ^ h ∧
    0 < delta a h ∧ delta a h < 1 ∧
    (∀ v ∈ block h, delta a h ≤ vacancy (graph h) (activity a h) v) ∧
    (∀ S ⊆ block h, #S % 2 = 1 →
      (∑ e ∈ inside (graph h) S, marginal (graph h) (activity a h) e) ≤
        (1 - delta a h) * ((#S : ℝ) - 1) / 2) := by
  have hp : 1 ≤ (h : ℝ) := by exact_mod_cast ph
  have ha : 1 ≤ a := by linarith
  have pa := zero_lt_one.trans_le ha
  refine ⟨pairs _,fun e he => ⟨graph_sub he, act_pos pa _ _⟩,degree_bound _,origin_edge ph,
    origin_activity _ _,?_,?_,fun _ hx => monomer ha big hx,fun _ sub odd => blossom ha big sub odd⟩
  · unfold delta
    positivity
  · unfold delta
    apply (div_lt_iff₀ (by positivity : 0 < 2 * a * (2 * h + 1 : ℝ))).mpr
    have v := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (h : ℝ))
    linarith

end DimerLimit.Ladder
