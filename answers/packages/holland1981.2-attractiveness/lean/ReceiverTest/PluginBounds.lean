module

public import ReceiverTest.PluginTaylor
public import ReceiverTest.PluginScale
public import ReceiverTest.PluginTails

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Plugin

def deviation (B L : ℝ) := 2*(L^2*B+L)

def allowance (B L : ℝ) :=
  (2*B*(2+B)+2)*deviation B L + (2+2*B+6*B^2)*L

def correction (n d N T : ℝ) :=
  n*(phi (N/n)-phi d) - deriv phi d*(T-n*d)

lemma deviation_bound {B L n d N T : ℝ} (hn : 1 ≤ n)
    (hd : 0 < d) (hdb : d ≤ B) (h : good n d L N T) :
    (N-n*d)^2 ≤ deviation B L*(n*d) := by
  have h₁ : (N-T)^2 ≤ (L*d)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h.1 _
  have h₂ : d ≤ B*n := hdb.trans (le_mul_of_one_le_right (hd.le.trans hdb) hn)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ L^2*d)
  rw [show N-n*d = (N-T)+(T-n*d) by ring,deviation]
  apply add_sq_le.trans
  linarith only [h₁,h.2,h₃]

lemma correction_bound {B L n d N T : ℝ} (hn : 1 ≤ n)
    (hd : 0 < d) (hdb : d ≤ B) (hL : 0 < L) (hv : 0 < N/n) (h : good n d L N T) :
    |correction n d N T| ≤ allowance B L := by
  have hn' : 0 < n := by linarith
  have hB := hd.trans_le hdb
  have h₁ := deviation_bound hn hd hdb h
  have h₂ : n * ((N/n - d)^2/d) ≤ deviation B L := by
    rw [show n * ((N/n - d)^2/d) = (N-n*d)^2/(n*d) by field_simp,
      div_le_iff₀ (by positivity)]
    exact h₁
  have h₃ : |n*(phi (N/n) - phi d - deriv phi d*(N/n-d))| ≤
      (2*B*(2+B)+2)*deviation B L := by
    rw [abs_mul,abs_of_pos hn']
    apply (mul_le_mul_of_nonneg_left (phi_error hd hv) hn'.le).trans
    rw [mul_left_comm]
    exact mul_le_mul (by gcongr) h₂ (by positivity) (by positivity)
  have h₄ : |deriv phi d*(N-T)| ≤ (2+2*B+6*B^2)*L := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left h.1 (abs_nonneg _)).trans
    rw [show |deriv phi d| * (L*d) = d*|deriv phi d| * L by ring]
    exact mul_le_mul_of_nonneg_right ((slope_bound hd).trans (by gcongr)) hL.le
  have he : correction n d N T = n*(phi (N/n) - phi d - deriv phi d*(N/n-d)) +
      deriv phi d*(N-T) := by unfold correction;field_simp;ring
  rw [he,allowance]
  exact (abs_add_le _ _).trans (add_le_add h₃ h₄)

private lemma uniform {α : Type} (z : ℕ → α) (G P : ℕ → α → Prop)
    (hz : ∀ᶠ i in atTop, G i (z i))
    (h : ∀ f : ℕ → α, (∀ᶠ i in atTop, G i (f i)) → ∀ᶠ i in atTop, P i (f i)) :
    ∀ᶠ i in atTop, ∀ x, G i x → P i x := by
  let bad := fun i x => G i x ∧ ¬ P i x
  let f := fun i => if ht : ∃ x, bad i x then ht.choose else z i
  have hg : ∀ᶠ i in atTop, G i (f i) := by
    filter_upwards [hz] with i hi
    unfold f
    split
    · next ht => exact ht.choose_spec.1
    · exact hi
  filter_upwards [h f hg] with i hi x hx
  by_contra hn
  have ht : ∃ y, bad i y := ⟨x,hx,hn⟩
  unfold f at hi
  rw [dite_eq_left ht] at hi
  exact ht.choose_spec.2 hi

def scale (n d : ℝ) := Real.sqrt n * Real.sqrt (projectedVariance d)

lemma uniform_estimates {k : ℕ → ℕ} {d : ℕ → ℝ} {a L δ : ℝ}
    (ha : 0 ≤ a) (hL : 0 < L) (hδ : 0 < δ)
    (hk : ∀ᶠ i in atTop, 0 < k i) (hd : ∀ᶠ i in atTop, 0 < d i)
    (hlim : Tendsto d atTop (𝓝 a)) (ht : Tendsto (fun i => (k i:ℝ)*d i^2) atTop atTop) :
    ∀ᶠ i in atTop, ∀ z : ℝ × ℝ, good (k i) (d i) L z.1 z.2 →
      |correction (k i) (d i) z.1 z.2| ≤ δ*scale (k i) (d i) ∧
      |scale (k i) (z.1/k i) - scale (k i) (d i)| ≤ δ*scale (k i) (d i) := by
  let B := a+1
  have hu := hlim.eventually_lt_const (show a < B by unfold B; linarith)
  refine uniform (fun i => (k i*d i,k i*d i)) _ _ ?_ ?_
  · filter_upwards [hd] with i hi
    exact ⟨by simp only [sub_self,abs_zero]; positivity,by simp only [sub_self, sq,zero_mul]; positivity⟩
  intro f hf
  have hb : ∀ᶠ i in atTop, ((f i).1 - k i * d i)^2 ≤ deviation B L*(k i*d i) := by
    filter_upwards [hk,hd,hu,hf] with i hn hi hu' h
    exact deviation_bound (by exact_mod_cast hn) hi hu'.le h
  let v := fun i => (f i).1 / (k i:ℝ)
  have hr : Tendsto (fun i => v i / d i) atTop (𝓝 1) :=
    total_relative _ hk hd (count_growth ha hd hlim ht) hb
  have hs := (scale_growth ha hd hlim ht).const_mul_atTop hδ
  have hratio := ((scale_ratio ha hd hlim hr).sub_const 1).abs
  rw [sub_self,abs_zero] at hratio
  filter_upwards [hk,hd,hu,hf,hr.eventually_const_lt zero_lt_one,hratio.eventually_lt_const hδ,
    hs.eventually (eventually_ge_atTop (allowance B L))] with i hn hi hu' h hpos hr' hs'
  have hv : 0 < v i := (zero_mul (d i)) ▸ (lt_div_iff₀ hi).mp hpos
  have hn' : 1 ≤ (k i:ℝ) := by exact_mod_cast hn
  refine ⟨(correction_bound hn' hi hu'.le hL hv h).trans hs',?_⟩
  have hq := Projection.residual_pos _ hi
  have hq' := Real.sqrt_pos.mpr hq
  have he : scale (k i) (v i) - scale (k i) (d i) =
      (Real.sqrt (projectedVariance (v i)) / Real.sqrt (projectedVariance (d i))-1) *
        scale (k i) (d i) := by unfold scale;field_simp
  have hn₀ : 0 ≤ scale (k i) (d i) := by unfold scale; positivity
  change |scale (k i) (v i) - scale (k i) (d i)| ≤ _
  rw [he,abs_mul,abs_of_nonneg hn₀]
  exact mul_le_mul_of_nonneg_right hr'.le hn₀

end Plugin

end ReceiverTest
