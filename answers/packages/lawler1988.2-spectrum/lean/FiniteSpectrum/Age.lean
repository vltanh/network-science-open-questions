module

public import FiniteSpectrum.Clock

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiniteSpectrum

variable {d l : ℕ} {r : ℝ}

lemma sink_one (f : Sites d 1 → ℝ) : sink f = f (.inr 0) := by
  simp [sink]

lemma read_index (f : Sites d 1 → ℝ) (x : Sites d 1) : read f (index x) = f x := by
  cases x with
  | inl i => simp [read,index,i.isLt]
  | inr i => simp [read,index,sink_one,Subsingleton.elim i 0]

lemma ageMass (d : ℕ) (r : ℝ) : (∑ x : Sites d 1, weights r x) = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [weights,← mul_sum,Fin.sum_univ_eq_sum_range (fun i => r^i)]
  simp only [sum_const,card_univ,Fintype.card_fin,one_smul]
  rw [mul_comm,geom_sum_mul_neg]
  ring

lemma ageSum (r : ℝ) (f : Sites d 1 → ℝ) :
    avg (weights r) f =
      (1-r) * (∑ i ∈ range d, r^i * read f i) + r^d * sink f := by
  rw [avg,Fintype.sum_sum_type,← Fin.sum_univ_eq_sum_range, mul_sum]
  simp [weights,read,sink_one,mul_assoc]

lemma ageInv (r : ℝ) (f : Sites d 1 → ℝ) :
    avg (weights r) (age r f) = avg (weights r) f := by
  unfold age
  rw [avg_step _ _ (ageMass d r), avg, Fintype.sum_sum_type, ageSum]
  have h : (∑ i : Fin d, weights r (.inl i) * tick f (.inl i)) =
      (1-r) * (∑ i ∈ range d, r^i * read f (i+1)) := by
    rw [← Fin.sum_univ_eq_sum_range,mul_sum]
    simp only [weights,tick,mul_assoc]
  rw [h]
  have htel := sum_range_sub' (fun i => r^i * read f i) d
  simp only [sum_sub_distrib,pow_succ',mul_assoc,← mul_sum] at htel
  rw [pow_zero,one_mul,show read f d = sink f by simp [read]] at htel
  have hlast : (∑ i : Fin 1, weights (d := d) r (.inr i) * tick f (.inr i)) = r^d * sink f := by
    simp [weights,tick]
  rw [hlast]
  linarith only [congrArg (fun t => (1-r)*t) htel]

/-- Verify the truncated geometric stationary law. `lem:age` -/
theorem ageStationary {d : ℕ} {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    Stationary (age (d := d) r) (weights r) := by
  have hr₁ : 0 < 1-r := sub_pos.mpr hu
  refine kernel (by decide) hr.le ?_ (ageMass d r) ?_ ?_ ?_ ?_ (ageInv r)
  · rintro (i|i) <;> simp only [weights] <;> positivity
  · rw [read_const (by decide : 0 < 1),mul_one]
  · intro f g h
    exact mul_le_mul_of_nonneg_left (read_le h 0) hr₁.le
  · intro f g
    rw [read_add,mul_add]
  · intro a f
    rw [read_mul,mul_left_comm]

lemma duration_pos (hd : 0 < d) (hr : 0 < r) : 0 < duration d r :=
  sum_pos (fun _ _ => by positivity) ⟨0,mem_range.mpr hd⟩

lemma ageDiff (hr : 0 ≤ r) (g : Sites d 1 → ℝ) (hg : Binary g)
    (t : ℕ) (x y : Sites d 1) :
    (age r)^[t] g x - (age r)^[t] g y ≤ r^t := by
  rw [← read_index ((age r)^[t] g) x, ← read_index ((age r)^[t] g) y, age, stepDiff (by decide)]
  have h (i : ℕ) : 0 ≤ read g i ∧ read g i ≤ 1 := by
    constructor
    · rw [← read_const (d := d) (by decide : 0 < 1) 0 i]
      exact read_le (fun z => by rcases hg z with h|h <;> simp [h]) i
    · rw [← read_const (d := d) (by decide : 0 < 1) 1 i]
      exact read_le (fun z => by rcases hg z with h|h <;> simp [h]) i
  exact mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (h _).1 |>.trans (h _).2)

/-- Compute the exact conductance of the age chain. `thm:age` -/
theorem ageCut {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    exactCut (age (d := d) r) (weights r) (1 / duration d r) := by
  have hp := ageStationary (d := d) hr hu
  have hf : forgets (age (d := d) r) d := clockForgets hd (by decide) _ _
  have ht := duration_pos hd hr
  constructor
  · intro g hg
    rw [one_div,inv_mul_le_iff₀ ht]
    exact finiteTime hp hf (fun f hb t _ => ageDiff hr.le f hb t) g hg
  · let g := spot (X := Sites d 1) (.inr 0)
    have hb : Binary g := by intro x; unfold g spot; split <;> simp
    have hg : avg (weights r) g = r^d := by simp [avg,g,spot,weights]
    have he : energy (age r) (weights r) g g = r^d * (1-r) := by
      rw [energy,sum_eq_single (.inr 0)]
      · simp [age,step,tick,g,spot,read,sink_one,weights,hd]
      · intro y _ hn
        simp [g,spot,hn]
      · simp
    refine ⟨g,hb,?_,?_⟩
    · rw [spread,hg]
      exact mul_pos (by positivity) (sub_pos.mpr (pow_lt_one₀ hr.le hu hd.ne'))
    · rw [he,spread,hg,div_mul_eq_mul_div,div_eq_iff ht.ne',one_mul,mul_assoc,mul_comm (1-r),
        duration,geom_sum_mul_neg]

/-- Realize an interior conductance and scale by interpolation. `thm:prescribed` -/
theorem prescribed {d : ℕ} {k a : ℝ} (hk : 0 < k) (ha : k < a)
    (hd : a < d * k) :
    ∃ r, 0 < r ∧ r < 1 ∧ Stationary (age (d := d) r) (weights r) ∧
      forgets (age (d := d) r) d ∧ exactCut (age (d := d) r) (weights r) (k / a) := by
  have hd₀ : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd; linarith)
  have hh : Continuous (duration d) := by unfold duration; fun_prop
  have hu : duration d 1 = d := by simp [duration]
  have hz : duration d 0 = 1 := by simp [duration,hd₀.ne']
  have hin : a / k ∈ Set.Ioo (duration d 0) (duration d 1) := by
    rw [hz,hu]
    exact ⟨(one_lt_div hk).mpr ha,(div_lt_iff₀ hk).mpr hd⟩
  obtain ⟨r,⟨hr,h₁⟩,he⟩ := intermediate_value_Ioo (zero_le_one' ℝ) hh.continuousOn hin
  refine ⟨r,hr,h₁,ageStationary hr h₁,clockForgets hd₀ (by decide) _ _,?_⟩
  simpa only [he,one_div,inv_div] using ageCut hd₀ hr h₁

/-- Make the scale exceed an arbitrary bound at fixed conductance. `thm:escape` -/
theorem escape {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∃ (d : ℕ) (a : ℝ) (P : Kernel (Sites d 1)) (μ : Sites d 1 → ℝ),
      0 < d ∧ k < a ∧ M < a ∧ Stationary P μ ∧ forgets P d ∧ exactCut P μ (k / a) := by
  let a := max k M + 1
  have ha : k < a := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have hb : M < a := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  obtain ⟨d,hd⟩ := exists_nat_gt (a/k)
  have he := (div_lt_iff₀ hk).mp hd
  obtain ⟨r,_,_,hp,hf,hg⟩ := prescribed hk ha he
  have hd₀ : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at he; linarith)
  exact ⟨d,a,age r,weights r,hd₀,ha,hb,hp,hf,hg⟩

end FiniteSpectrum
