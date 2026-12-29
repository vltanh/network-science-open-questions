module

public import EdgeOrders.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

open Filter Topology

namespace Window

variable {ι : Type} {l : Filter ι} {d f g : ι → ℝ} {a b : ℝ}

theorem log_power (hd : Tendsto d l atTop) (k : ℕ) :
    Tendsto (fun i => Real.log (d i)^k/d i) l (𝓝 0) := by
  simpa only [Function.comp_def, one_mul,add_zero] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp hd

theorem log_small (hd : Tendsto d l atTop) :
    Tendsto (fun i => Real.log (d i)/d i) l (𝓝 0) := by
  simpa using log_power hd 1

/-- Convergence with an error smaller than the inverse logarithm of d. -/
structure LogLimit (l : Filter ι) (d f : ι → ℝ) (a : ℝ) : Prop where
  limit : Tendsto f l (𝓝 a)
  scaled : Tendsto (fun i => (f i-a)*Real.log (d i)) l (𝓝 0)

namespace LogLimit

theorem of_scaled (hd : Tendsto d l atTop)
    (h : Tendsto (fun i => (f i-a)*Real.log (d i)) l (𝓝 0)) : LogLimit l d f a := by
  refine ⟨Metric.tendsto_nhds.mpr ?_,h⟩
  intro ε hε
  have hl := Real.tendsto_log_atTop.comp hd
  filter_upwards [hl.eventually (eventually_ge_atTop 1), Metric.tendsto_nhds.mp h ε hε]
    with i hi he
  rw [Real.dist_eq,sub_zero,abs_mul] at he
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (le_mul_of_one_le_right (abs_nonneg _)
    (show 1 ≤ |Real.log (d i)| from hi.trans (le_abs_self _))) he

theorem of_power (hd : Tendsto d l atTop) (k : ℕ) (C : ℝ)
    (h : ∀ᶠ i in l, |f i-a|^k ≤ C/d i) : LogLimit l d f a := by
  apply of_scaled hd
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : Tendsto (fun i => C*(Real.log (d i)^k/d i)) l (𝓝 0) := by
    simpa only [mul_zero] using (log_power hd k).const_mul C
  filter_upwards [hd.eventually (eventually_ge_atTop 1), h,
    ht.eventually_lt_const (pow_pos hε k)] with i hi hb hu
  have h0 := Real.log_nonneg hi
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg h0]
  apply lt_of_pow_lt_pow_left₀ k hε.le
  rw [mul_pow]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb (pow_nonneg h0 k)) (by
    simpa only [div_mul_eq_mul_div,mul_div_assoc] using hu)

theorem const (a : ℝ) : LogLimit l d (fun _ => a) a :=
  ⟨tendsto_const_nhds, by simpa using (tendsto_const_nhds (x:=(0:ℝ)) (f:=l))⟩

theorem congr (h : LogLimit l d f a) (hfg : f =ᶠ[l] g) : LogLimit l d g a :=
  ⟨h.limit.congr' hfg,h.scaled.congr' (by filter_upwards [hfg] with i hi; rw [hi])⟩

theorem add (h : LogLimit l d f a) (k : LogLimit l d g b) :
    LogLimit l d (fun i => f i+g i) (a+b) := by
  refine ⟨h.limit.add k.limit,?_⟩
  have he := h.scaled.add k.scaled
  rw [add_zero] at he
  exact he.congr' (Eventually.of_forall fun _ => by ring)

theorem sub (h : LogLimit l d f a) (k : LogLimit l d g b) :
    LogLimit l d (fun i => f i-g i) (a-b) := by
  refine ⟨h.limit.sub k.limit,?_⟩
  have he := h.scaled.sub k.scaled
  rw [sub_zero] at he
  exact he.congr' (Eventually.of_forall fun _ => by ring)

theorem mul (h : LogLimit l d f a) (k : LogLimit l d g b) :
    LogLimit l d (fun i => f i*g i) (a*b) := by
  refine ⟨h.limit.mul k.limit,?_⟩
  have he := (h.scaled.mul k.limit).add (k.scaled.const_mul a)
  rw [zero_mul,mul_zero,add_zero] at he
  exact he.congr' (Eventually.of_forall fun _ => by ring)

theorem div (h : LogLimit l d f a) (k : LogLimit l d g b) (hb : b ≠ 0) :
    LogLimit l d (fun i => f i/g i) (a/b) := by
  refine ⟨h.limit.div k.limit hb,?_⟩
  have he := ((h.scaled.mul_const b).sub (k.scaled.const_mul a)).div
    (k.limit.mul_const b) (mul_ne_zero hb hb)
  rw [zero_mul,mul_zero,sub_zero,zero_div] at he
  refine he.congr' ?_
  filter_upwards [k.limit.eventually_ne hb] with i hi
  simp only [Pi.div_apply]
  field_simp
  ring

end LogLimit

end Window

end EdgeOrders
