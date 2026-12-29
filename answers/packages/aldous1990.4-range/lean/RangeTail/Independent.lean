module

public import RangeTail.Starts
public import RangeTail.Tail

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace RangeTail

/-- Finite expectation formula for the Poisson law censored at k. -/
lemma poissonCap_censored (k : ℕ) (s : ℝ) :
    poissonCap k s = (∑ j ∈ range k, (j : ℝ) * atom j s) + k * (1-cdf k s) := by
  induction k with
  | zero => simp [poissonCap]
  | succ k ih =>
    unfold poissonCap at *
    rw [shortage_succ,sum_range_succ,cdf_succ,Nat.cast_succ]
    linarith

private lemma single_step {z y : ℕ} {s p : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p)
    (hy : y ≤ 1) :
    shortage (z-y) s - shortage z (s+p) ≤ cdf z s * (p - y) := by
  have h1 := shortage_tangent z hs (add_nonneg hs hp)
  rcases show y = 0 ∨ y = 1 by omega with rfl | rfl
  · simp only [Nat.sub_zero,Nat.cast_zero]
    linarith
  · cases z with
    | zero => simp
    | succ z =>
      rw [shortage_succ z s] at h1
      simp only [Nat.add_sub_cancel,Nat.cast_one]
      linarith

variable {V Ω J : Type} [Fintype V] [Fintype J] (X : ℕ → Ω → V)

omit [Fintype V] in
lemma visits_known (i : ℕ) (v : V) : Known X i (fun ω => visits X i ω v) := by
  intro ω η he
  exact sum_congr rfl fun t ht => by rw [he _ (mem_range.mp ht)]

omit [Fintype V] in
private lemma single_lower (m k : ℕ) (v : V) {p : ℝ} (hp : 0 ≤ p) (ω : Ω) :
    poissonCap k (m * p) - (min k (visits X m ω v) : ℕ) ≤
      ∑ i ∈ range m, cdf (k - visits X i ω v) ((↑(m-(i+1)) : ℝ)*p) *
        (p - (hit (X i ω) v : ℝ)) := by
  let F (i : ℕ) := shortage (k - visits X i ω v) ((↑(m-i) : ℝ)*p)
  have h1 (i : ℕ) (hi : i ∈ range m) : F (i+1) - F i ≤
      cdf (k - visits X i ω v) ((↑(m-(i+1)) : ℝ)*p) * (p - (hit (X i ω) v : ℝ)) := by
    have hu : m-i = m-(i+1)+1 := by have := mem_range.mp hi; omega
    unfold F
    rw [hu,Nat.cast_add,Nat.cast_one,add_mul,one_mul,visits_succ,Nat.sub_add_eq]
    exact single_step (by positivity) hp (hit_le _ _)
  have hd := sum_le_sum h1
  rw [sum_range_sub] at hd
  apply le_trans _ hd
  have h2 : (↑(k - visits X m ω v) : ℝ) + ↑(min k (visits X m ω v)) = k := by
    exact_mod_cast Nat.sub_add_min_cancel k (visits X m ω v)
  have h0 : visits X 0 ω v = 0 := by simp [visits]
  simp only [F,h0,Nat.sub_zero,Nat.sub_self,Nat.cast_zero,zero_mul,shortage_parameter_zero,
    poissonCap]
  linarith

/-- Predictable weighted difference between an independent sample and its distribution. -/
def iidDifference (π : V → ℝ) (H : ℕ → Ω → V → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  ∑ v, H i ω v * (π v - (hit (X i ω) v : ℝ))

variable [Fintype Ω] {μ : Ω → ℝ} {π : V → ℝ} {m : ℕ}

lemma iid_difference_tail (h :
    Walk μ X m π (fun _ => π) (fun _ => False)) (hm : 0 < m)
    (H : ℕ → Ω → V → ℝ) (hk : ∀ i v, Known X i (fun ω => H i ω v))
    (hh : ∀ i ω v, 0 ≤ H i ω v ∧ H i ω v ≤ 1) (x : ℝ) (hx : 0 ≤ x) :
    prob μ (fun ω => x ≤ ∑ i ∈ range m, iidDifference X π H i ω) ≤
      exp (-(x^2)/(2*m)) := by
  have hb (i : ℕ) (_ : i < m) (ω : Ω) : |iidDifference X π H i ω| ≤ 1 := by
    have h1 : 0 ≤ ∑ v, H i ω v * π v := sum_nonneg fun v _ =>
      mul_nonneg (hh i ω v).1 (h.stationaryLaw.nonneg v)
    have h2 : ∑ v, H i ω v * π v ≤ 1 :=
      (sum_le_sum (s := univ) fun v _ =>
        mul_le_of_le_one_left (h.stationaryLaw.nonneg v) (hh i ω v).2).trans_eq h.stationaryLaw.total
    unfold iidDifference
    simp only [mul_sub, sum_sub_distrib]
    have h3 : (∑ v, H i ω v * (hit (X i ω) v : ℝ)) = H i ω (X i ω) := by simp [hit]
    rw [h3,abs_le]
    constructor <;> linarith [hh i ω (X i ω)]
  have hD (i : ℕ) : Known X (i+1) (iidDifference X π H i) := by
    intro ω η he
    apply sum_congr rfl
    intro v _
    simp only [(hk i v).mono (Nat.le_succ i) ω η he, he i (Nat.lt_succ_self _)]
  suffices prob μ (fun ω => x ≤ ∑ i ∈ range m, iidDifference X π H i ω) ≤
      exp (-(x^2)/(2*m*(1:ℝ)^2)) by simpa using this
  apply concentration μ (iidDifference X π H) m 1 x hm (by positivity) hx h.nonneg h.total hb
  intro i hi f _ hf
  have hF : Known X i f := by
    intro ω η he
    exact hf ω η fun j hj => (hD j).mono hj ω η he
  simp only [iidDifference, mul_sum]
  rw [sum_comm]
  apply le_of_eq
  apply sum_eq_zero
  intro v _
  have hg : Known X i (fun ω => f ω * H i ω v) :=
    fun ω η he => by simp only [hF ω η he,hk i v ω η he]
  have hs := (h.step i hi _ hg v).symm
  simp only [trans,ite_self] at hs
  rw [← sub_eq_zero,← sum_sub_distrib] at hs
  simpa only [mul_assoc,mul_sub] using hs

/-- Independent sampling attains the Poisson value for every capped reward.
See `thm:iidreward`. -/
theorem iidRewardLower (V J : Type) [Fintype V] [Nonempty V] [Fintype J]
    (m : ℕ) (hm : 0 < m) (π : V → ℝ) (hπ : Law π)
    (k : V → J → ℕ) (w : V → J → ℝ)
    (hw : ∀ v j, 0 ≤ w v j) (ht : ∀ v, ∑ j, w v j ≤ 1)
    (x : ℝ) (hx : 0 ≤ x) :
    prob (wordMass π (fun _ => π) (fun _ => False) m) (fun ω =>
      (∑ v, ∑ j, w v j * (min (k v j) (visits (coord V m) m ω v) : ℕ)) ≤
        (∑ v, ∑ j, w v j * poissonCap (k v j) (m * π v)) - x) ≤
      Real.exp (-(x^2)/(2*m)) := by
  let X := coord V m
  let μ := wordMass π (fun _ => π) (fun _ => False) m
  have h : Walk μ X m π (fun _ => π) (fun _ => False) :=
    wordWalk V m π (fun _ => π) _ hπ (fun _ => hπ) (fun v j => mul_comm _ _)
  let H (i : ℕ) (ω : Fin m → V) (v : V) := ∑ j,
    w v j * cdf (k v j - visits X i ω v) ((↑(m-(i+1)) : ℝ)*π v)
  have hk (i : ℕ) (v : V) : Known X i (fun ω => H i ω v) := by
    intro ω η he
    simp only [H, visits_known X i v ω η he]
  have hh (i : ℕ) (ω : Fin m → V) (v : V) : 0 ≤ H i ω v ∧ H i ω v ≤ 1 := by
    have hp := mul_nonneg (Nat.cast_nonneg (m-(i+1))) (hπ.nonneg v)
    constructor
    · exact sum_nonneg fun j _ => mul_nonneg (hw v j) (cdf_nonneg _ hp)
    · exact le_trans (sum_le_sum fun j _ =>
        mul_le_of_le_one_right (hw v j) (cdf_le_one _ hp)) (ht v)
  apply le_trans _ (iid_difference_tail X h hm H hk hh x hx)
  apply h.toLaw.prob_mono
  intro ω hω
  apply (le_sub_comm.mp hω).trans
  rw [← sum_sub_distrib]
  simp only [iidDifference]
  rw [sum_comm (s := range m)]
  apply sum_le_sum
  intro v _
  simp only [H, sum_mul]
  rw [← sum_sub_distrib, sum_comm (s := range m)]
  apply sum_le_sum
  intro j _
  rw [← mul_sub]
  simpa only [mul_sum, mul_assoc] using
    mul_le_mul_of_nonneg_left (single_lower X m (k v j) v (hπ.nonneg v) ω) (hw v j)

/-- A nondecreasing concave sequence is a mixture of caps after truncation. -/
lemma capWeights (f : ℕ → ℝ) (m : ℕ) (h0 : f 0 = 0)
    (hinc : ∀ i, f i ≤ f (i+1))
    (hdec : ∀ i, f (i+2) - f (i+1) ≤ f (i+1) - f i) :
    ∃ w : Fin m → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j ≤ f 1) ∧
      ∀ x : ℕ, f (min m x) = ∑ j, w j * (min (j.val+1) x : ℕ) := by
  let d (i : ℕ) := if i < m then f (i+1) - f i else 0
  let w (j : ℕ) := d j - d (j+1)
  have hd (i : ℕ) : d (i+1) ≤ d i := by
    by_cases hi : i+1 < m
    · simp only [d, ite_eq_left hi, ite_eq_left (show i < m by omega)]
      exact hdec i
    simp only [d, ite_eq_right hi]
    split
    · exact sub_nonneg.mpr (hinc _)
    · exact le_rfl
  have ht (i : ℕ) : (∑ j ∈ range i, w j) = d 0 - d i := sum_range_sub' d i
  have hm : d m = 0 := by simp [d]
  refine ⟨fun j => w j.val, fun j => sub_nonneg.mpr (hd _), ?_, ?_⟩
  · rw [Fin.sum_univ_eq_sum_range w m, ht, hm, sub_zero]
    unfold d
    split
    · simp [h0]
    · simpa [h0] using hinc 0
  intro x
  rw [Fin.sum_univ_eq_sum_range (fun j => w j * (min (j+1) x : ℕ)) m]
  induction x with
  | zero => simp [h0]
  | succ x ih =>
    rw [← sub_eq_zero]
    have hs (j : ℕ) :
        w j * (min (j+1) (x+1) : ℕ) - w j * (min (j+1) x : ℕ) =
        if x ≤ j then w j else 0 := by
      split
      · rw [min_eq_right (by omega), min_eq_right (by omega), Nat.cast_succ]
        ring
      · rw [min_eq_left (by omega), min_eq_left (by omega), sub_self]
    have hf : ((range m).filter (fun j => x ≤ j)) = Ico x m :=
      ext fun j => by simp [and_comm]
    have hg := sum_congr (s₁ := range m) rfl fun j _ => hs j
    rw [sum_sub_distrib, ← sum_filter, hf, ← ih] at hg
    by_cases hx : x < m
    · rw [sum_Ico_eq_sub _ hx.le, ht, ht, hm, min_eq_right hx.le] at hg
      rw [min_eq_right hx]
      simp only [d, ite_eq_left hx] at hg
      linarith
    · rw [Ico_eq_empty_of_le (not_lt.mp hx), sum_empty,
        min_eq_left (not_lt.mp hx)] at hg
      rw [min_eq_left (by omega)]
      linarith

/-- A normalized nondecreasing concave sequence is a mixture of caps after truncation. -/
theorem capDecomposition (f : ℕ → ℝ) (m : ℕ) (h0 : f 0 = 0) (h1 : f 1 ≤ 1)
    (hinc : ∀ i, f i ≤ f (i+1))
    (hdec : ∀ i, f (i+2) - f (i+1) ≤ f (i+1) - f i) :
    ∃ w : Fin m → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j ≤ 1) ∧
      ∀ x : ℕ, f (min m x) = ∑ j, w j * (min (j.val+1) x : ℕ) := by
  obtain ⟨w,hw,ht,h⟩ := capWeights f m h0 hinc hdec
  exact ⟨w,hw,ht.trans h1,h⟩

end RangeTail
