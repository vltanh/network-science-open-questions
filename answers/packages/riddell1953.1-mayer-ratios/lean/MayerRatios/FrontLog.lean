module

public import MayerRatios.FrontLoss
public import MayerRatios.FiniteBulk

@[expose] public section

namespace MayerRatios.Front

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d n m : ℕ} {f a b v : Space d → ℝ} {M s t : ℝ} {A B : Set (Space d)}

open Shore

variable {z : ℂ}

def term (f a : Space d → ℝ) (z : ℂ) (n : ℕ) :=
  (signed f a (n+1):ℂ) * z^(n+1)

def smallLog (f a : Space d → ℝ) (z : ℂ) := ∑' n, term f a z n

lemma signed_norm (hz : ‖z‖ ≤ 1) (f a : Space d → ℝ) (n : ℕ) :
    ‖term f a z n‖ ≤ |linked f a (n+1)| := by
  rw [term,norm_mul,Complex.norm_real,signed,Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,
    abs_one,one_pow,one_mul,norm_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

lemma termSum (hf : Repulsive f) (ha : Field a) (hm : mild a) (hh : controlled f a M)
    (hz : ‖z‖ ≤ 1) : Summable (term f a z) := by
  refine Summable.of_norm_bounded (root_total hf ha hm hh ha).1 fun n => ?_
  refine (signed_norm hz f a n).trans ?_
  rw [abs_of_nonneg (linked_nn hf hm _),linked]
  exact div_le_self (integral_nonneg fun x => mul_nonneg (ha.nonneg x)
    (root_nonneg hf hm x _)) (by simp)

lemma grand_exp (hf : Repulsive f) (ha : Field a) (hm : mild a) (hh : controlled f a M)
    (hz : ‖z‖ ≤ 1) : grand f a z = Complex.exp (smallLog f a z) := by
  have hs : Summable (fun n => (signed f a n:ℂ)*z^n) :=
    (summable_nat_add_iff 1).mp (termSum hf ha hm hh hz)
  have h := Finite.exponential (Fields.coeff_zero f a) (show signed f a 0 = 0 from rfl)
    (rates hf ha) (Finite.gas_summable _ _ (Fields.coeff_range hf ha) z) hs
  rw [hs.tsum_eq_zero_add,show signed f a 0 = 0 from rfl,Complex.ofReal_zero,zero_mul,zero_add] at h
  exact h

lemma logLoss (hf : Repulsive f) (ha : Field a) (hm : mild a) (hh : controlled f a M)
    (hb : Field b) (hn : mild b) (hle : b ≤ a) (hz : ‖z‖ ≤ 1) :
    ‖smallLog f b z - smallLog f a z‖ ≤ M * ∫ x, (a x - b x) := by
  have hs := termSum hf ha hm hh hz
  have ht := termSum hf hb hn (weaken hf hn hm hle hh) hz
  obtain ⟨hi,hu⟩ := root_total hf ha hm hh (lower_field ha hb hle).1
  rw [norm_sub_rev,smallLog,smallLog,← hs.tsum_sub ht]
  refine (norm_tsum_le_tsum_norm (hs.sub ht).norm).trans
    (((hs.sub ht).norm.tsum_le_tsum (fun n => ?_) hi).trans hu)
  have he := linked_le hf ha hm hh hb hn hle (n+1)
  refine le_trans ?_ (loss hf ha hb hle n)
  rw [term,term,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,signed,signed,
    ← mul_sub,Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (sub_nonneg.mpr he),norm_pow]
  exact mul_le_of_le_one_right (sub_nonneg.mpr he) (pow_le_one₀ (norm_nonneg _) hz)

lemma availLoss (hf : Repulsive f) (Y : Scene d) (x : Space d) :
    1 - avail f Y x ≤ ∑ i, f (x - Y.2 i) := by
  have h := product_drop (u:=fun _ => 1) (w:=fun i => 1 - f (x - Y.2 i))
    (fun _ => sub_nonneg.mpr (hf.le_one _)) (fun _ => sub_le_self _ (hf.nonneg _)) univ
  simpa [avail] using h

lemma dampLoss (hf : Repulsive f) (ha : Field a) (hs : 0 ≤ s) (ha' : ∀ x, a x ≤ s)
    (Y : Scene d) :
    (∫ x, a x - damp f Y a x) ≤ s * (Y.1 * mass f) := by
  have hi (i : Fin Y.1) (_ : i ∈ univ) := hf.integrable.comp_sub_right (Y.2 i)
  have h := (integrable_finsetSum _ hi).const_mul s
  calc
    _ ≤ ∫ x, s * ∑ i, f (x - Y.2 i) := by
      refine integral_mono (ha.int.sub (dampField hf ha Y).int) h fun x => ?_
      change a x - a x * avail f Y x ≤ _
      rw [← mul_one_sub]
      exact mul_le_mul (ha' x) (availLoss hf Y x) (sub_nonneg.mpr (availLimits hf Y x).2) hs
    _ = _ := by
      rw [integral_const_mul,integral_finsetSum _ hi]
      simp only [integral_sub_right_eq_self,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mass]

lemma dampBound (hf : Repulsive f) (ha : Field a) (hs : 0 ≤ s) (ha' : ∀ x, a x ≤ s)
    (hM : 0 ≤ M) (hh : controlled f a M) (hz : ‖z‖ ≤ 1) (Y : Scene d) :
    ‖grand f (damp f Y a) z‖ ≤ ‖grand f a z‖ * Real.exp (s*M*mass f)^Y.1 := by
  let b := damp f Y a
  have hb : Field b := dampField hf ha Y
  have hl : b ≤ a := damp_le hf ha Y
  have hm : mild a := ⟨ha.meas,ha.nonneg,s,ha'⟩
  have hn : mild b := ⟨hb.meas,hb.nonneg,s,fun x => (hl x).trans (ha' x)⟩
  have hu := (Complex.re_le_norm _).trans ((logLoss hf ha hm hh hb hn hl hz).trans
    (mul_le_mul_of_nonneg_left (dampLoss hf ha hs ha' Y) hM))
  rw [Complex.sub_re] at hu
  rw [grand_exp hf hb hn (weaken hf hn hm hl hh) hz,grand_exp hf ha hm hh hz,
    Complex.norm_exp, Complex.norm_exp,← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
  linarith only [hu]

end
end MayerRatios.Front
