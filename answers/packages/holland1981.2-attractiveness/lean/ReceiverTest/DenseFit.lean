module

public import ReceiverTest.DenseQuadratic
public import ReceiverTest.DenseEntropy
public import ReceiverTest.ProfileLower

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Dense

open Score

variable {n : ℕ} {x : Fin n → ℝ} {b : ℝ}

def profile (A : Digraph n) (f : Bool) :=
  if f then Margins.fullSup A else Margins.senderSup A

def shift (x : Fin n → ℝ) (b : ℝ) (A : Digraph n) (w : Effects n) (t : ℝ) :=
  fitLog A (fun i => Real.log (x i) + w.1 i) w.2 (Real.log b + t)

def base (x : Fin n → ℝ) (b : ℝ) (A : Digraph n) := shift x b A 0 0

def partition (x : Fin n → ℝ) (b : ℝ) (w : Effects n) (t : ℝ) : Grid n :=
  fun i j => Real.log (denom (tilt (x i) (sh w i j)) (tilt (x j) (sh w j i)) (tilt b t))

def gGrid (x : Fin n → ℝ) (b : ℝ) (w : Effects n) : Grid n :=
  fun i j => grad (x i) (x j) b (sh w i j) (sh w j i)

def mGrid (x : Fin n → ℝ) (b : ℝ) (w : Effects n) : Grid n :=
  fun i j => muProb (tilt (x i) (sh w i j)) (tilt (x j) (sh w j i)) b

def deltaM (x : Fin n → ℝ) (b : ℝ) (A : Digraph n) (w : Effects n) :=
  mutualCount A - off (mGrid x b w)/2

def logGrid (x : Fin n → ℝ) (b : ℝ) (w : Effects n) : Grid n :=
  fun i j => logPart (x i) (x j) b (sh w i j) (sh w j i)

lemma gain_eq_profile (A : Digraph n) :
    receiverGain A = 2*(profile A true - profile A false) := rfl

lemma shift_le (x : Fin n → ℝ) (b : ℝ) (A : Digraph n)
    {w : Effects n} {f : Bool} (ha : admissible f w) (t : ℝ) :
    shift x b A w t ≤ profile A f := by
  cases f
  · simp only [shift, ha rfl]
    exact Margins.sender_bound A _ _
  · exact Margins.full_bound A _ _ _

lemma profile_le (x : Fin n → ℝ) (b : ℝ) (A : Digraph n) {f : Bool} {B : ℝ}
    (hs : ∀ w, admissible f w → ∀ t, shift x b A w t ≤ B) : profile A f ≤ B := by
  have hl (u v : Fin n → ℝ) (ρ : ℝ) (hv : f = false → v = 0) : fitLog A u v ρ ≤ B := by
    have h := hs (fun i => u i - Real.log (x i),v) hv (ρ-Real.log b)
    simpa [shift] using h
  cases f
  · apply csSup_le (Set.range_nonempty (fun w : (Fin n → ℝ) × ℝ => fitLog A w.1 0 w.2))
    rintro _ ⟨w,rfl⟩
    exact hl _ _ _ (fun _ => rfl)
  · apply csSup_le (Set.range_nonempty (fun w : (Fin n → ℝ) × (Fin n → ℝ) × ℝ =>
      fitLog A w.1 w.2.1 w.2.2))
    rintro _ ⟨w,rfl⟩
    exact hl _ _ _ (by simp)

lemma partition_comm (x : Fin n → ℝ) (b : ℝ) (w : Effects n) (t : ℝ) (i j : Fin n) :
    partition x b w t j i = partition x b w t i j := by
  unfold partition
  rw [denom_comm]

lemma shift_eq (hx : ∀ i, 0 < x i) (hb : 0 < b) (A : Digraph n) (w : Effects n) (t : ℝ) :
    shift x b A w t =
      (∑ i, (∑ j, arc A i j)*(Real.log (x i)+w.1 i)) +
      (∑ j, (∑ i, arc A i j)*w.2 j) + mutualCount A*(Real.log b + t) -
      off (partition x b w t)/2 := by
  simp only [shift, fitLog, likelihood, Real.log_exp, mutualCount]
  congr 2
  refine off_congr fun i j _ => ?_
  simp only [partition, denom, sh, tilt, Real.exp_add, Real.exp_log (hx _), Real.exp_log hb]
  congr 1
  ring

lemma dot_arc (A : Digraph n) (w h : Effects n) :
    dot (arc A) (w-h) =
      (∑ i, (∑ j, arc A i j)*(w.1 i-h.1 i)) +
      ∑ j, (∑ i, arc A i j)*(w.2 j-h.2 j) := by
  simp only [dot, sh, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, mul_add, sum_add_distrib, sum_mul]
  congr 1
  exact sum_comm

lemma shift_diff (hx : ∀ i, 0 < x i) (hb : 0 < b) (A : Digraph n)
    (w h : Effects n) (t : ℝ) :
    shift x b A w t - shift x b A h 0 =
      dot (arc A) (w-h) + mutualCount A*t -
      (off (partition x b w t) - off (partition x b h 0))/2 := by
  rw [shift_eq hx hb, shift_eq hx hb, dot_arc]
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  ring

lemma dot_prob (x : Fin n → ℝ) (b : ℝ) (A : Digraph n) (w : Effects n) :
    dot (arc A) w = dot (centeredArc x b A) w +
      off (fun i j => arcProb (x i) (x j) b * sh w i j) := by
  rw [dot_centered, ← offAdd, dot, mainDiagonal]
  have h : (∑ i, arc A i i * sh w i i) = 0 := by simp [arc]
  rw [h, add_zero]
  refine off_congr fun i j hij => ?_
  simp [centeredArc, hij, sub_mul]

lemma shift_base (hx : ∀ i, 0 < x i) (hb : 0 < b) (A : Digraph n) (h : Effects n) :
    2*(shift x b A h 0 - base x b A) =
      2*dot (centeredArc x b A) h - off (logGrid x b h) := by
  have hp : ∀ i j, logGrid x b h i j =
      partition x b h 0 i j - partition x b 0 0 i j -
      (arcProb (x i) (x j) b * sh h i j + arcProb (x j) (x i) b * sh h j i) := by
    intro i j
    simp [logGrid, logPart, partition, tilt, sh]
  rw [base, shift_diff hx hb, sub_zero, dot_prob, off_congr (fun i j _ => hp i j),
    offSub, offSub, offAdd, reverse (fun i j => arcProb (x i) (x j) b * sh h i j)]
  ring

lemma mutual_spread (x : Fin n → ℝ) (b : ℝ) (A : Digraph n) (h : Effects n)
    (hn : 4 ≤ n) {q β : ℝ} (hb : 0 ≤ β)
    (he : |deltaM x b A h| ≤ (n:ℝ)^2*q^2*β) :
    ∃ m : ℝ, |m| ≤ q^2*(4*β) ∧ off (fun i j => mGrid x b h i j + m) = 2*mutualCount A := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (0:ℝ) < n := by linarith
  have hp : (0:ℝ) < n*(n-1:ℝ) := mul_pos h₀ (by linarith)
  refine ⟨2*deltaM x b A h/(n*((n:ℝ)-1)), ?_, ?_⟩
  · rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), abs_of_pos hp, div_le_iff₀ hp]
    apply le_trans (mul_le_mul_of_nonneg_left he (by norm_num))
    have ht : (2:ℝ)*n^2 ≤ 4*(n*((n:ℝ)-1)) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ q^2*β by positivity)]
  · rw [offAdd, off_const, mul_div_cancel₀ _ hp.ne', deltaM]
    ring

lemma gain_from_residual (hx : ∀ i, 0 < x i) (hb : 0 < b) (A : Digraph n)
    {f : Bool} {R : Grid n} {h : Effects n} (ha : admissible f h)
    (hm : arcMatch (centeredArc x b A) R f) {m B : ℝ} (hB : 0 ≤ B)
    (hM : off (fun i j => mGrid x b h i j + m) = 2*mutualCount A)
    (he : ∀ (w : Effects n) (t : ℝ) (i j : Fin n), i ≠ j →
      (arcProb (x i) (x j) b + R i j) * sh (w-h) i j +
      (arcProb (x j) (x i) b + R j i) * sh (w-h) j i +
      (mGrid x b h i j + m)*t - (partition x b w t i j - partition x b h 0 i j) ≤ B) :
    2*(profile A f - shift x b A h 0) ≤ (n:ℝ)^2*B := by
  suffices hu : profile A f ≤ shift x b A h 0 + (n:ℝ)^2*B/2 by linarith
  apply profile_le x b
  intro w hw t
  let s := fun i j => (arcProb (x i) (x j) b + R i j) * sh (w-h) i j
  have hs : dot (arc A) (w-h) = off s := by
    rw [dot_prob x b, hm (w-h) (hw.sub ha)]
    simp only [s, add_mul, offAdd, add_comm]
  have hc := off_bound' hB _ (he w t)
  have hh : off (fun i j => (mGrid x b h i j + m)*t) = 2*mutualCount A*t := by
    simp only [mul_comm _ t,off_mul,hM]
  rw [offSub, offAdd, offAdd, reverse s, hh, offSub, ← hs] at hc
  linarith only [hc,shift_diff hx hb A w h t, hs]

/-- The residuals of the margins and mutual count control the profile gain above
a trial tilt. See `lem:residual`. -/
lemma profile_bound {c C q L α β : ℝ} (hr : regular x b c C q)
    (hn : 4 ≤ n) (hL : 1 ≤ L) (hc : ∀ i j, Estimates L q (x i) (x j) b)
    (A : Digraph n) {f : Bool} {R : Grid n} {h : Effects n} (ha : admissible f h)
    (hh : small h 1) (hm : arcMatch (centeredArc x b A) R f)
    (hg : ∀ i j, i ≠ j → |R i j - gGrid x b h i j| ≤ q*α)
    (hβ : 0 ≤ β) (he : |deltaM x b A h| ≤ (n:ℝ)^2*q^2*β)
    (hs : L*(2*α+q*(4*β)) ≤ 1/2) (ht : L*(4*β) ≤ 1/2) :
    |2*(profile A f - shift x b A h 0)| ≤ (n:ℝ)^2*loss L q α (4*β) := by
  obtain ⟨m,hm',hM⟩ := mutual_spread x b A h hn hβ he
  have hq := hr.2.2.1
  have hL' : 0 < L := by linarith
  rw [abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr (shift_le x b A ha 0)))]
  refine gain_from_residual hr.pos hr.bpos A ha hm (by unfold loss; positivity) hM ?_
  intro w t i j hij
  have hh' := entropy (tilt_pos (hr.pos i) _) (tilt_pos (hr.pos j) _) hr.bpos hq
    ((hc i j).mass _ _ (hh i j) (hh j i)) (hg i j hij) (hg j i hij.symm)
    hm' hs ht (sh (w-h) i j) (sh (w-h) j i) t
  have hk (i j : Fin n) : arcProb (tilt (x i) (sh h i j)) (tilt (x j) (sh h j i)) b +
      (R i j - gGrid x b h i j) = arcProb (x i) (x j) b + R i j := by
    unfold gGrid grad; ring
  have ht' (y : ℝ) (i j : Fin n) :
      tilt (tilt y (sh h i j)) (sh (w-h) i j) = tilt y (sh w i j) := by
    rw [← tilt_add, sh_sub, add_sub_cancel]
  rw [hk, hk, ht', ht'] at hh'
  have hb0 : tilt b 0 = b := by simp [tilt]
  unfold partition
  rw [hb0]
  exact hh'

end Dense
end ReceiverTest
