module

public import MayerRatios.Defs
public import MayerRatios.Shift
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace MayerRatios.Angular

open Filter Topology Finset
open scoped Classical
noncomputable section

variable {t b c B q : ℝ} {a : ℕ × ℕ → ℝ} {v : ℕ → ℝ}

def block (t : ℝ) (a : ℕ × ℕ → ℝ) (i : ℕ × ℕ) (z : ℂ) : ℂ :=
  (a i : ℂ) * z^i.1 * (1 + t*z)^i.2

def major (t : ℝ) (a : ℕ × ℕ → ℝ) (b : ℝ) (i : ℕ × ℕ) :=
  a i * b^i.1 * (1 + t*b)^i.2

def slice (c : ℝ) (a : ℕ × ℕ → ℝ) (i : ℕ × ℕ) :=
  if (i.2:ℝ) < c * i.1 then a i else 0

lemma expansion (t : ℝ) (a : ℕ × ℕ → ℝ) (i : ℕ × ℕ) (z : ℂ) :
    HasSum (fun n => (term t a n i : ℂ) * z^n) (block t a i z) := by
  rw [← hasSum_nat_add_iff' i.1]
  have h₀ : (∑ n ∈ range i.1, (term t a n i : ℂ) * z^n) = 0 := by
    refine sum_eq_zero fun n hn => ?_
    simp only [term,weight,ite_eq_right (not_le.mpr (mem_range.mp hn)),mul_zero,
      Complex.ofReal_zero,zero_mul]
  rw [h₀,sub_zero]
  have eq : block t a i z =
      ∑ n ∈ range (i.2+1), (term t a (n+i.1) i : ℂ) * z^(n+i.1) := by
    rw [block,add_comm (1:ℂ),add_pow,mul_sum]
    refine sum_congr rfl fun n _ => ?_
    simp only [term,weight,ite_eq_left (Nat.le_add_left _ _),Nat.add_sub_cancel,
      Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,mul_pow,one_pow,pow_add]
    ring
  rw [eq]
  refine hasSum_sum_of_ne_finset_zero (s := range (i.2+1)) fun n hn => ?_
  have h : i.2 < n := by simpa [mem_range] using hn
  simp [term,weight,Nat.choose_eq_zero_of_lt h]

lemma expand_real (t : ℝ) (a : ℕ × ℕ → ℝ) (i : ℕ × ℕ) (b : ℝ) :
    HasSum (fun n => term t a n i * b^n) (major t a b i) := by
  apply Complex.hasSum_ofReal.mp
  simpa only [block,major,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_one,Complex.ofReal_pow] using expansion t a i (b:ℂ)

lemma nonneg (ht : 0 < t) (ha : ∀ i, 0 ≤ a i) (n : ℕ) (i : ℕ × ℕ) :
    0 ≤ term t a n i :=
  mul_nonneg (ha i) (weight_nonneg ht.le _ _ _)

private lemma tensor (ht : 0 < t) (ha : ∀ i, 0 ≤ a i)
    (hv : ∀ n, HasSum (term t a n) (v n)) (hb : 0 ≤ b)
    (h : Summable (fun n => v n * b^n)) :
    Summable (fun p : ℕ × (ℕ × ℕ) => term t a p.1 p.2 * b^p.1) := by
  have hp : 0 ≤ (fun p : ℕ × (ℕ × ℕ) => term t a p.1 p.2 * b^p.1) :=
    fun p => mul_nonneg (nonneg ht ha p.1 p.2) (pow_nonneg hb p.1)
  exact (summable_prod_of_nonneg hp).mpr ⟨fun n => ((hv n).mul_right (b^n)).summable,
    h.congr fun n => ((hv n).mul_right (b^n)).tsum_eq.symm⟩

lemma full (ht : 0 < t) (ha : ∀ i, 0 ≤ a i) (hv : ∀ n, HasSum (term t a n) (v n))
    (cap : ∀ n, v n ≤ 1) (hb : 0 ≤ b) (hl : b < 1) :
    Summable (fun p : ℕ × (ℕ × ℕ) => term t a p.1 p.2 * b^p.1) := by
  refine tensor ht ha hv hb (Summable.of_nonneg_of_le ?_ ?_ (summable_geometric_of_lt_one hb hl))
  · intro n
    exact mul_nonneg ((hv n).nonneg (nonneg ht ha n)) (pow_nonneg hb n)
  · intro n
    exact mul_le_of_le_one_left (pow_nonneg hb _) (cap _)

lemma major_sum (ht : 0 < t) (ha : ∀ i, 0 ≤ a i) (hv : ∀ n, HasSum (term t a n) (v n))
    (cap : ∀ n, v n ≤ 1) (hb : 0 ≤ b) (hl : b < 1) :
    Summable (major t a b) :=
  (full ht ha hv cap hb hl).prod_symm.prod.congr (fun i => (expand_real t a i b).tsum_eq)

lemma slice_nonneg (c : ℝ) (ha : ∀ i, 0 ≤ a i) (i : ℕ × ℕ) : 0 ≤ slice c a i := by
  unfold slice
  split
  · exact ha i
  · exact le_rfl

private lemma slice_rows (ht : 0 < t) (hc : 0 < c) (ha : ∀ i, 0 ≤ a i)
    (hv : ∀ n, HasSum (term t a n) (v n)) (n : ℕ) :
    Summable (term t (slice c a) n) ∧
      (∑' i, term t (slice c a) n i) ≤ rare t c a n := by
  let R := fun i : ℕ × ℕ => if (i.2:ℝ) < c*n then term t a n i else 0
  have hp (i) : 0 ≤ R i := by
    unfold R
    split
    exacts [nonneg ht ha n i,le_rfl]
  have hr : Summable R := by
    refine Summable.of_nonneg_of_le hp ?_ (hv n).summable
    intro i
    unfold R
    split
    exacts [le_rfl,nonneg ht ha n i]
  have hb (i : ℕ × ℕ) : term t (slice c a) n i ≤ R i := by
    by_cases hs : (i.2:ℝ) < c*i.1
    · by_cases hk : i.1 ≤ n
      · have hj := hs.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hc.le)
        simp only [R,term,slice,ite_eq_left hs,ite_eq_left hj,le_refl]
      simpa only [term,weight,ite_eq_right hk,mul_zero] using hp i
    simpa only [term,slice,ite_eq_right hs,zero_mul] using hp i
  have hs := Summable.of_nonneg_of_le (nonneg ht (slice_nonneg c ha) n) hb hr
  exact ⟨hs,hs.tsum_le_tsum hb hr⟩

lemma slice_sum (ht : 0 < t) (hc : 0 < c) (hB : 0 ≤ B) (hq : 0 < q)
    (ha : ∀ i, 0 ≤ a i) (hv : ∀ n, HasSum (term t a n) (v n))
    (hr : ∀ n, rare t c a n ≤ B * q^n) (hb : 0 ≤ b) (hl : q*b < 1) :
    Summable (major t (slice c a) b) := by
  have hn := slice_nonneg c ha
  have h := slice_rows ht hc ha hv
  have hs : Summable (fun n => (∑' i, term t (slice c a) n i) * b^n) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (mul_nonneg hq.le hb) hl).mul_left B) fun n => ?_
    rw [Real.norm_eq_abs,abs_le,mul_pow,← mul_assoc]
    constructor
    · exact le_trans (neg_nonpos.mpr (by positivity))
        (mul_nonneg (tsum_nonneg (nonneg ht hn n)) (pow_nonneg hb n))
    · exact mul_le_mul_of_nonneg_right ((h n).2.trans (hr n)) (pow_nonneg hb n)
  exact (tensor ht hn (fun n => (h n).1.hasSum) hb hs).prod_symm.prod.congr
    (fun i => (expand_real t (slice c a) i b).tsum_eq)

lemma identity (ht : 0 < t) (ha : ∀ i, 0 ≤ a i) (hv : ∀ n, HasSum (term t a n) (v n))
    (cap : ∀ n, v n ≤ 1) (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun n => (v n:ℂ) * z^n) (∑' i, block t a i z) := by
  let G := fun n i => (term t a n i : ℂ) * z^n
  have hs : Summable (Function.uncurry G) := by
    refine Summable.of_norm_bounded (full ht ha hv cap (norm_nonneg z) hz) fun p => ?_
    change ‖(term t a p.1 p.2 : ℂ) * z^p.1‖ ≤ _
    rw [norm_mul,Complex.norm_of_nonneg (nonneg ht ha _ _),norm_pow]
  have rows (n : ℕ) : HasSum (G n) ((v n:ℂ) * z^n) :=
    (Complex.hasSum_ofReal.mpr (hv n)).mul_right _
  have he : (∑' i, block t a i z) = ∑' p, Function.uncurry G p := by
    rw [hs.tsum_prod]
    change _ = ∑' n, ∑' i, G n i
    rw [← hs.tsum_comm]
    exact tsum_congr fun i => (expansion t a i z).tsum_eq.symm
  rw [he]
  exact hs.hasSum.prod_fiberwise rows

end
end MayerRatios.Angular
