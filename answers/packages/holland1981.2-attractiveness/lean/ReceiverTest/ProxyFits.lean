module

public import ReceiverTest.DenseDefs
public import ReceiverTest.DevianceBound

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest
namespace Dense

open Score

namespace Proxy

private lemma log_bounds {z r : ℝ} (hz : |z| ≤ r) (hr : 0 < r) (hs : r ≤ 1/20) :
    0 < 1+z ∧ |Real.log (1+z)-z| ≤ 2*r^2 ∧ |Real.log (1+z)| ≤ 2*r := by
  have h₁ := abs_le.mp hz
  have hp : 0 < 1+z := by linarith
  have h₂ : Real.log (1+z) ≤ z := by linarith [Real.log_le_sub_one_of_pos hp]
  have h₃ := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h₃
  have h₄ : (1+z)⁻¹-1 + z ≤ 2*r^2 := by
    rw [show (1+z)⁻¹-1+z = z^2/(1+z) by field_simp;ring,div_le_iff₀ hp]
    have h := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs] at h
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1/2 ≤ 1+z) (sq_nonneg r)]
  exact ⟨hp,abs_le.mpr ⟨by linarith,by nlinarith⟩,abs_le.mpr ⟨by nlinarith,by linarith⟩⟩

variable {n : ℕ}

private def row (x : Fin n → ℝ) (Z : Grid n) (i : Fin n) :=
  (∑ j, Z i j)/(n*x i)

private def col (Z : Grid n) (d : ℝ) (j : Fin n) := inSum Z j/d
private def shift (Z : Grid n) (d : ℝ) := total Z/(n*d)

private def fitP (x : Fin n → ℝ) (Z : Grid n) (d : ℝ) (f : Bool) : Effects n :=
  (fun i => Real.log (1+row x Z i), fun j =>
    if f then Real.log (1+col Z d j)-Real.log (1+shift Z d) else 0)

private def fitL (x : Fin n → ℝ) (Z : Grid n) (d : ℝ) (f : Bool) : Effects n :=
  (row x Z, fun j => if f then col Z d j-shift Z d else 0)

structure Data (x : Fin n → ℝ) (Z : Grid n) (d r : ℝ) : Prop where
  hn : 4 ≤ n
  hx : ∀ i, 0 < x i
  hd : d = ∑ i, x i
  hr : 0 < r
  hs : r ≤ 1/20
  hm : MarginsOK x Z d r

private lemma sum_in (Z : Grid n) : ∑ j, inSum Z j = total Z := sum_comm

variable {x : Fin n → ℝ} {Z : Grid n} {d r : ℝ}

namespace Data

variable (p : Data x Z d r)
include p

private lemma npos : 0 < (n:ℝ) := by
  have hn := p.hn
  exact_mod_cast (by omega : 0 < n)

private lemma dpos : 0 < d := by
  have hn := p.hn
  rw [p.hd]
  exact sum_pos (fun i _ => p.hx i) ⟨⟨0,by omega⟩,mem_univ _⟩

private lemma row_bound (i : Fin n) : |row x Z i| ≤ r := by
  have hp := mul_pos p.npos (p.hx i)
  rw [row,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm r]
  exact p.hm.rows i

private lemma col_bound (j : Fin n) : |col Z d j| ≤ r := by
  rw [col,abs_div,abs_of_pos p.dpos,div_le_iff₀ p.dpos,mul_comm r]
  exact p.hm.cols j

private lemma shift_bound : |shift Z d| ≤ r := by
  have hp := mul_pos p.npos p.dpos
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := p.hn;omega)
  have hs : Real.sqrt n ≤ n := by
    apply le_of_sq_le_sq _ p.npos.le
    rw [Real.sq_sqrt p.npos.le]
    nlinarith
  rw [shift,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm r]
  exact p.hm.aggregate.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs p.dpos.le) p.hr.le)

private lemma small_values (f : Bool) (i j : Fin n) :
    |sh (fitP x Z d f) i j| ≤ 10*r ∧ |sh (fitL x Z d f) i j| ≤ 10*r ∧
    |sh (fitP x Z d f) i j - sh (fitL x Z d f) i j| ≤ 20*r^2 := by
  obtain ⟨_,h₁,h₂⟩ := log_bounds (p.row_bound i) p.hr p.hs
  obtain ⟨_,h₃,h₄⟩ := log_bounds (p.col_bound j) p.hr p.hs
  obtain ⟨_,h₅,h₆⟩ := log_bounds p.shift_bound p.hr p.hs
  have hr := p.hr
  have h₇ := p.row_bound i
  have h₈ := p.col_bound j
  have h₉ := p.shift_bound
  cases f <;> simp only [fitP,fitL,sh,ite_true,ite_false,Bool.false_eq_true,abs_le] at * <;>
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

private lemma sum_row : ∑ i, x i*row x Z i = d*shift Z d := by
  have hn := p.npos
  have hd := p.dpos
  calc
    _ = ∑ i, (∑ j, Z i j)/n := by
      refine sum_congr rfl fun i _ => ?_
      have hx := p.hx i
      unfold row
      field_simp
    _ = _ := by rw [← sum_div];unfold shift total;field_simp

private lemma sum_col : ∑ j, col Z d j = n*shift Z d := by
  have hn := p.npos
  have hd := p.dpos
  unfold col shift
  rw [← sum_div,sum_in]
  field_simp

end Data

private lemma dot_split (Z : Grid n) (w : Effects n) :
    dot Z w = (∑ i, (∑ j, Z i j)*w.1 i) + ∑ j, inSum Z j*w.2 j := by
  unfold dot inSum sh
  simp only [mul_add,sum_add_distrib,sum_mul]
  rw [sum_comm (f := fun i j => Z i j*w.2 j)]

private lemma fit_of_sums (Z H : Grid n) (f : Bool)
    (hr : ∀ i, ∑ j, H i j = ∑ j, Z i j)
    (hc : f = true → ∀ j, inSum H j = inSum Z j) : meanFit Z H f := by
  intro w hw
  rw [dot_split,dot_split]
  simp only [hr]
  cases f
  · simp [hw rfl]
  · simp only [hc rfl]

namespace Data

variable (p : Data x Z d r)
include p

private lemma row_exp (i : Fin n) :
    Real.exp (Real.log (1+row x Z i)) = 1+row x Z i :=
  Real.exp_log (log_bounds (p.row_bound i) p.hr p.hs).1

private lemma col_exp (j : Fin n) :
    Real.exp ((fitP x Z d true).2 j) = (1+col Z d j)/(1+shift Z d) := by
  simp only [fitP,ite_true,Real.exp_sub]
  rw [Real.exp_log (log_bounds (p.col_bound j) p.hr p.hs).1,
    Real.exp_log (log_bounds p.shift_bound p.hr p.hs).1]

private lemma sum_exp (f : Bool) :
    ∑ j, Real.exp ((fitP x Z d f).2 j) = (n:ℝ) := by
  cases f
  · simp [fitP]
  have hp := (log_bounds p.shift_bound p.hr p.hs).1
  simp only [p.col_exp,← sum_div,sum_add_distrib,p.sum_col,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp

private lemma sum_lin (f : Bool) : ∑ j, (fitL x Z d f).2 j = (0:ℝ) := by
  cases f <;> simp [fitL,sum_sub_distrib,p.sum_col]

private lemma fitP_rows (f : Bool) (i : Fin n) :
    ∑ j, tiltGrid x (fitP x Z d f) i j = ∑ j, Z i j := by
  have hn := p.npos
  have hi := p.hx i
  simp only [tiltGrid,poissonGrad,sh,Real.exp_add,← mul_sum,sum_sub_distrib,
    p.sum_exp,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change x i * (Real.exp (Real.log (1+row x Z i))*n-n*1) = _
  rw [p.row_exp,row]
  field_simp
  ring

private lemma fitP_cols (j : Fin n) :
    inSum (tiltGrid x (fitP x Z d true)) j = inSum Z j := by
  have hd := p.dpos
  have ht := (log_bounds p.shift_bound p.hr p.hs).1
  have h₁ : ∑ i, x i*Real.exp ((fitP x Z d true).1 i) = d*(1+shift Z d) := by
    change ∑ i, x i*Real.exp (Real.log (1+row x Z i)) = _
    simp only [p.row_exp,mul_add,mul_one,sum_add_distrib,p.sum_row]
    rw [← p.hd]
  simp only [inSum,tiltGrid,poissonGrad,sh,Real.exp_add,mul_sub,mul_one,
    ← mul_assoc,sum_sub_distrib,← sum_mul,h₁]
  rw [← p.hd,p.col_exp]
  unfold col inSum
  field_simp
  ring

private lemma fitL_rows (f : Bool) (i : Fin n) :
    ∑ j, linGrid x (fitL x Z d f) i j = ∑ j, Z i j := by
  have hn := p.npos
  have hi := p.hx i
  simp only [linGrid,sh,← mul_sum,sum_add_distrib,p.sum_lin,add_zero,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  change x i * (n*row x Z i) = _
  unfold row
  field_simp

private lemma fitL_cols (j : Fin n) :
    inSum (linGrid x (fitL x Z d true)) j = inSum Z j := by
  have hd := p.dpos
  simp only [inSum,linGrid,sh,fitL,ite_true,mul_add,sum_add_distrib,p.sum_row,← sum_mul]
  rw [← p.hd]
  unfold col inSum
  field_simp
  ring

private lemma fits : ProxyFits x Z r (fitP x Z d) (fitL x Z d) where
  valid := by intro f hf; funext j; simp [fitP,hf]
  validLin := by intro f hf; funext j; simp [fitL,hf]
  fit := fun f => fit_of_sums _ _ f (p.fitP_rows f) (by rintro rfl; exact p.fitP_cols)
  fitLin := fun f => fit_of_sums _ _ f (p.fitL_rows f) (by rintro rfl; exact p.fitL_cols)
  bounded := fun f i j => (p.small_values f i j).1
  boundedLin := fun f i j => (p.small_values f i j).2.1
  diff := fun f i j => (p.small_values f i j).2.2

end Data

private def augmented (x : Fin n → ℝ) (Z : Grid n) : Grid n :=
  fun i j => Z i j + x i

private lemma poisson_value (x : Fin n → ℝ) (Z : Grid n) (w : Effects n)
    (h : ∀ i, ∑ j, tiltGrid x w i j = ∑ j, Z i j) :
    poissonValue x Z w = 2*(dot (augmented x Z) w - total Z) := by
  have ht : total (tiltGrid x w) = total Z := sum_congr rfl fun i _ => h i
  rw [poissonValue,← ht,dot,dot,total]
  congr 1
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold augmented poissonPart tiltGrid poissonGrad
  ring

private lemma linear_value (x : Fin n → ℝ) (Z : Grid n) (w : Effects n)
    (h : dot Z w = dot (linGrid x w) w) :
    linValue x Z w = dot Z w := by
  rw [linValue]
  have he : (∑ i, ∑ j, x i*(sh w i j)^2) = dot Z w := by
    rw [h,dot]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [linGrid,sq,mul_assoc]
  rw [he]
  ring

private lemma diff (G : Grid n) (w v : Effects n) (hw : w.1 = v.1) (hv : v.2 = 0) :
    dot G w - dot G v = ∑ j, inSum G j*w.2 j := by
  simp [dot_split,hw,hv]

private lemma fold_rem (d z : ℝ) (hd : 0 < d) :
    2*((d+z)*Real.log (1+z/d))-z*(z/d) = rem d z+2*z := by
  rw [rem,D,show (d+z)/d = 1+z/d by rw [add_div,div_self hd.ne']]
  ring

private lemma gain_identity (Z : Grid n) (d : ℝ) (hd : 0 < d) (hn : 0 < (n:ℝ)) :
    2*(∑ j, (d+inSum Z j)*(Real.log (1+col Z d j)-Real.log (1+shift Z d))) -
      (∑ j, inSum Z j * (col Z d j-shift Z d)) =
      (∑ j, rem d (inSum Z j)) - rem (n*d) (total Z) := by
  let L := Real.log (1+shift Z d)
  have hs : (∑ j, (d+inSum Z j)) = n*d+total Z := by
    simp [sum_add_distrib,sum_in]
  have h₁ : 2*(∑ j, (d+inSum Z j)*Real.log (1+col Z d j)) -
      (∑ j, inSum Z j * col Z d j) =
      (∑ j, rem d (inSum Z j)) + 2*total Z := by
    rw [mul_sum,← sum_sub_distrib]
    simp only [col,fold_rem d _ hd,sum_add_distrib,← mul_sum,sum_in]
  have h₂ : 2*((n*d+total Z)*L) - total Z*shift Z d =
      rem (n*d) (total Z)+2*total Z := fold_rem _ _ (mul_pos hn hd)
  have h₃ :
      (∑ j, (d+inSum Z j)*(Real.log (1+col Z d j)-Real.log (1+shift Z d))) =
      (∑ j, (d+inSum Z j)*Real.log (1+col Z d j)) - (n*d+total Z)*L := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hs,L]
  have h₄ : (∑ j, inSum Z j*(col Z d j-shift Z d)) =
      (∑ j, inSum Z j*col Z d j) - total Z*shift Z d := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,sum_in]
  rw [h₃,h₄]
  linarith only [h₁,h₂]

namespace Data

variable (p : Data x Z d r)
include p

private lemma values :
    (poissonValue x Z (fitP x Z d true)-poissonValue x Z (fitP x Z d false)) -
      (linValue x Z (fitL x Z d true)-linValue x Z (fitL x Z d false)) =
      (∑ j, rem d (inSum Z j)) - rem (n*d) (total Z) := by
  have hP (f : Bool) := poisson_value x Z (fitP x Z d f) (p.fitP_rows f)
  have hL (f : Bool) := linear_value x Z (fitL x Z d f)
    (p.fits.fitLin f _ (p.fits.validLin f))
  have he : (fitP x Z d false).2 = 0 := p.fits.valid false rfl
  have he' : (fitL x Z d false).2 = 0 := p.fits.validLin false rfl
  have ha (j) : inSum (augmented x Z) j = d+inSum Z j := by
    simp only [inSum,augmented,sum_add_distrib,← p.hd,add_comm d]
  rw [hP,hP,hL,hL,← mul_sub,sub_sub_sub_cancel_right,
    diff _ (fitP x Z d true) (fitP x Z d false) rfl he,
    diff _ (fitL x Z d true) (fitL x Z d false) rfl he']
  simp only [ha,fitP,fitL,ite_true]
  exact gain_identity Z d p.dpos p.npos

private lemma total_bound : |rem (n*d) (total Z)| ≤ 10*d*r^2 := by
  have hd := p.dpos
  have hn := p.npos
  have hr := p.hr
  have h₁ : 0 ≤ n*d+total Z := by
    have h := (abs_le.mp p.shift_bound).1
    rw [shift,le_div_iff₀ (mul_pos hn hd)] at h
    nlinarith [mul_le_mul_of_nonneg_right p.hs (mul_pos hn hd).le,mul_pos hn hd]
  obtain ⟨h₂,h₃⟩ := quadratic_bounds _ _ h₁ (mul_pos hn hd)
  rw [add_sub_cancel_left,mul_div_assoc] at h₃
  have h₄ : (total Z)^2/(n*d) ≤ d*r^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) p.hm.aggregate 2
    rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hn.le] at h
    rw [div_le_iff₀ (mul_pos hn hd)]
    exact h.trans_eq (by ring)
  rw [rem,abs_le]
  have h₅ : 0 ≤ d*r^2 := by positivity
  exact ⟨by linarith,by linarith⟩

end Data

end Proxy

/-- On the margin event the Poisson and linear fits have a common first-order term. See `lem:quadratic`. -/
theorem proxyFits {n : ℕ} (x : Fin n → ℝ) (Z : Grid n) (d r : ℝ) (hn : 4 ≤ n)
    (hx : ∀ i, 0 < x i) (hd : d = ∑ i, x i) (hr : 0 < r) (hs : r ≤ 1/20)
    (hm : MarginsOK x Z d r) :
    ∃ h l : Bool → Effects n, ProxyFits x Z r h l ∧
      ((poissonValue x Z (h true)-poissonValue x Z (h false)) -
        (linValue x Z (l true)-linValue x Z (l false)) =
        (∑ j, rem d (inSum Z j)) - rem (n*d) (total Z)) ∧
      |rem (n*d) (total Z)| ≤ 10*d*r^2 := by
  have p : Proxy.Data x Z d r := ⟨hn,hx,hd,hr,hs,hm⟩
  exact ⟨Proxy.fitP x Z d, Proxy.fitL x Z d, p.fits, p.values, p.total_bound⟩

end Dense

end ReceiverTest
