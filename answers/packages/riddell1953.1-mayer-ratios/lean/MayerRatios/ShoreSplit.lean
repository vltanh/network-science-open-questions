module

public import MayerRatios.ShoreBase
public import MayerRatios.ShoreScene

@[expose] public section

namespace MayerRatios.Shore

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f v k h b : Space d → ℝ} {z t : ℝ} {A : Set (Space d)}

def damp (f : Space d → ℝ) (Y : Scene d) (v : Space d → ℝ) (x : Space d) :=
  v x * avail f Y x

lemma damp_meas (hf : Repulsive f) (hv : Measurable v) :
    Measurable (Function.uncurry fun Y => damp f Y v) :=
  (hv.comp measurable_snd).mul (avail_meas hf measurable_fst measurable_snd)

lemma dampField (hf : Repulsive f) (hv : Field v) (Y : Scene d) :
    Field (damp f Y v) :=
  hv.mult (avail_meas hf measurable_const measurable_id) (availLimits hf Y)

lemma damp_le (hf : Repulsive f) (hv : Field v) (Y : Scene d) :
    damp f Y v ≤ v :=
  fun x => mul_le_of_le_one_right (hv.nonneg _) (availLimits hf Y x).2

def factors (b : Space d → ℝ) (Y : Scene d) := ∏ i, b (Y.2 i)

lemma factors_meas (hb : Measurable b) : Measurable (factors b) :=
  mult_meas (d := d) (Y := id) measurable_id (b := fun _ => b) (hb.comp measurable_snd)

lemma factorRange (hb : ∀ x, 0 ≤ b x ∧ b x ≤ 1) (Y : Scene d) :
    0 ≤ factors b Y ∧ factors b Y ≤ 1 :=
  ⟨prod_nonneg fun _ _ => (hb _).1,
    prod_le_one₀ (fun _ _ => (hb _).1) fun _ _ => (hb _).2⟩

lemma factors_cons (b : Space d → ℝ) (Y : Scene d) (x : Space d) :
    factors b (addPoint x Y) = b x * factors b Y := by
  change (∏ i : Fin (Y.1+1), b (Fin.cons (α := fun _ => Space d) x Y.2 i)) = _
  rw [Fin.prod_univ_succ]
  simp [factors]

namespace Split

def future (f v k : Space d → ℝ) (z t : ℝ) (Y : Scene d) (x : Space d) :=
  damp f Y v x + (z-t)*damp f Y k x

lemma future_meas (hf : Repulsive f) (hv : Field v) (hk : Field k) (z t : ℝ) :
    Measurable (Function.uncurry (future f v k z t)) :=
  (damp_meas hf hv.meas).add (measurable_const.mul (damp_meas hf hk.meas))

lemma future_field (hf : Repulsive f) (hv : Field v) (hk : Field k) (ht : t ≤ z) (Y : Scene d) :
    Field (future f v k z t Y) :=
  (dampField hf hv Y).plus ((dampField hf hk Y).times (sub_nonneg.mpr ht))

lemma future_le (hf : Repulsive f) (hv : Field v) (hk : Field k) (ht : t ∈ Set.Icc 0 z)
    (Y : Scene d) : future f v k z t Y ≤ fun x => v x + z*k x := by
  intro x
  exact add_le_add (damp_le hf hv Y x)
    (mul_le_mul (sub_le_self z ht.1) (damp_le hf hk Y x) ((dampField hf hk Y).nonneg x)
      (ht.1.trans ht.2))

lemma future_cons (hf : Repulsive f) (Y : Scene d) (x : Space d) :
    future f v k z t (addPoint x Y) = blocked f (future f v k z t Y) x := by
  funext y
  simp only [future, blocked, damp, availAdd hf]
  ring

def U (f v k b : Space d → ℝ) (z t : ℝ) (Y : Scene d) :=
  factors b Y * part f (future f v k z t Y)

def V (f v k b : Space d → ℝ) (z t : ℝ) (Y : Scene d) :=
  -(factors b Y * response f (future f v k z t Y) (damp f Y k))

lemma continuous (hf : Repulsive f) (hv : Field v) (hk : Field k) (Y : Scene d) :
    ContinuousOn (fun t => U f v k b z t Y) (Set.Icc 0 z) :=
  continuousOn_const.mul
    ((partPath hf (dampField hf hv Y) (dampField hf hk Y)).1.comp
      (continuousOn_const.sub continuousOn_id) (fun _ ht => sub_nonneg.mpr ht.2))

lemma derivative (hf : Repulsive f) (hv : Field v) (hk : Field k) (ht : t < z) (Y : Scene d) :
    HasDerivAt (fun s => U f v k b z s Y) (V f v k b z t Y) t := by
  have hs := (partPath hf (dampField hf hv Y) (dampField hf hk Y)).2 (z-t)
    (sub_pos.mpr ht)
  simpa only [Function.comp_def, mul_neg, mul_one] using!
    (hs.comp t ((hasDerivAt_id' t).const_sub z)).const_mul (factors b Y)

lemma balance (hf : Repulsive f) (Y : Scene d) :
    V f v (fun x => h x*b x) b z t Y +
      (∫ x, h x * avail f Y x * U f v (fun y => h y*b y) b z t (addPoint x Y)) = 0 := by
  rw [V, ← neg_eq_iff_add_eq_zero, neg_neg, response, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [U, factors_cons, future_cons hf, damp]
  ring

lemma limits (hf : Repulsive f) (hv : Field v) (hk : Field k)
    (hb : ∀ x, 0 ≤ b x ∧ b x ≤ 1) (ht : t ∈ Set.Icc 0 z) (Y : Scene d) :
    let m := (1 + ∫ x, k x) * Real.exp (∫ x, v x + z*k x)
    |U f v k b z t Y| ≤ m ∧ |V f v k b z t Y| ≤ m := by
  have hn : 0 ≤ ∫ x, k x := integral_nonneg hk.nonneg
  have ha := future_field hf hv hk ht.2 Y
  have hr := hk.times (ht.1.trans ht.2)
  have hi := integral_mono ha.int (hv.plus hr).int (future_le hf hv hk ht Y)
  have he := Real.exp_le_exp.mpr hi
  obtain ⟨hp,hq⟩ := responseBound hf ha (dampField hf hk Y)
  obtain ⟨hc,hd⟩ := factorRange hb Y
  dsimp only [U,V]
  rw [abs_of_nonneg (mul_nonneg hc (Fields.part_pos hf ha).le),abs_neg,
    abs_of_nonneg (mul_nonneg hc hp)]
  constructor
  · refine (mul_le_of_le_one_left (Fields.part_pos hf ha).le hd).trans
      (((partRange hf ha).2.trans he).trans ?_)
    exact le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_right hn)
  · refine (mul_le_of_le_one_left hp hd).trans (hq.trans ?_)
    exact mul_le_mul ((integral_mono (dampField hf hk Y).int hk.int (damp_le hf hk Y)).trans
      (le_add_of_nonneg_left zero_le_one)) he (Real.exp_pos _).le (add_nonneg zero_le_one hn)

end Split

open Split

/-- Integrating the marked particles leaves the gas in the sum of the fields.
A factor b can be applied at each marked particle. -/
theorem superpose (hf : Repulsive f) (hv : Field v) (hh : Field h) (hb : Measurable b)
    (hb' : ∀ x, 0 ≤ b x ∧ b x ≤ 1) (hz : 0 ≤ z) :
    (∫ Y, factors b Y * part f (damp f Y v) ∂ensemble f h z) =
      part f (fun x => v x + z*(h x*b x)) := by
  have h0 (w : Space d → ℝ) : damp f ⟨0,Fin.elim0⟩ w = w := by
    funext x
    simp [damp, avail]
  rcases hz.eq_or_lt with rfl|hz
  · rw [ensembleEmpty hf hh]
    simp [factors, h0]
  let k := fun x => h x*b x
  have hk := hh.mult hb hb'
  have hm : 0 < (1 + ∫ x, k x) * Real.exp (∫ x, v x + z*k x) :=
    mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg hk.nonneg)) (Real.exp_pos _)
  have hp := ensemblePath hf hh hz (U := U f v k b z) (V := V f v k b z)
    (fun t _ => (factors_meas hb).mul (measurablePart hf (future_meas hf hv hk z t)))
    (fun t _ => ((factors_meas hb).mul (response_meas hf (future_meas hf hv hk z t)
      (damp_meas hf hk.meas))).neg)
    (continuous hf hv hk) (fun _ ht => derivative hf hv hk ht.2) hm
    (fun _ ht Y => (limits hf hv hk hb' ht Y).1)
    (fun _ ht Y => (limits hf hv hk hb' (Set.Ioo_subset_Icc_self ht) Y).2)
  let p := fun t => ∫ Y, U f v k b z t Y ∂ensemble f h t
  have hd (t) (ht : t ∈ Set.Ioo 0 z) : HasDerivAt p 0 t := by
    have he := hp.2 t ht
    simp only [k,balance hf,integral_zero] at he
    exact he
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope p (fun _ => 0) hz hp.1 hd
  have heq : p z = p 0 :=
    sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hz.ne'))
  unfold p at heq
  rw [ensembleEmpty hf hh] at heq
  have ha (Y : Scene d) : future f v k z z Y = damp f Y v := by
    funext x
    simp [future]
  have hc : future f v k z 0 ⟨0,Fin.elim0⟩ = fun x => v x + z*k x := by
    funext x
    simp [future, h0]
  simpa only [U, ha, hc, show factors b ⟨0,Fin.elim0⟩ = 1 by simp [factors],
    one_mul] using! heq

lemma combine (hf : Repulsive f) (hv : Field v) (hh : Field h) (hz : 0 ≤ z) :
    (∫ Y, part f (damp f Y v) ∂ensemble f h z) = part f (fun x => v x + z*h x) := by
  simpa [factors] using
    superpose hf hv hh (b := fun _ => 1) measurable_const (by simp) hz

lemma ensembleIntegral (hf : Repulsive f) (hh : Field h) (hz : 0 ≤ z) :
    (∫ _ : Scene d, (1:ℝ) ∂ensemble f h z) = part f (fun x => z*h x) := by
  have h0 (Y : Scene d) : damp f Y (fun _ => 0) = fun _ => 0 := by
    funext x
    simp [damp]
  simpa [h0,partZero hf] using combine hf emptyField hh hz

lemma ensembleAvail (hf : Repulsive f) (hh : Field h) (hz : 0 ≤ z) (x : Space d) :
    (∫ Y, avail f Y x ∂ensemble f h z) = part f (blocked f (fun y => z*h y) x) := by
  have h0 (Y : Scene d) : damp f Y (fun _ => 0) = fun _ => 0 := by
    funext u
    simp [damp]
  have hi := superpose hf emptyField hh (b := fun y => 1 - f (x-y))
    (measurable_const.sub (hf.meas.comp (measurable_const.sub measurable_id)))
    (fun _ => ⟨sub_nonneg.mpr (hf.le_one _),sub_le_self _ (hf.nonneg _)⟩) hz
  simp only [h0,partZero hf,mul_one,zero_add,← mul_assoc] at hi
  exact hi

end
end MayerRatios.Shore
