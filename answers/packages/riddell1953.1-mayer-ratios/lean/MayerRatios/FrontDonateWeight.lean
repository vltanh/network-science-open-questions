module

public import MayerRatios.FrontBasic
public import MayerRatios.FrontAttachPermute
public import MayerRatios.ShoreFieldMark

@[expose] public section

namespace MayerRatios.Front

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d n m : ℕ} {f a b v : Space d → ℝ} {M s t : ℝ} {A B : Set (Space d)}

namespace Donation

def mix (a b : Space d → ℝ) (t : ℝ) (x : Space d) := a x + t*b x

lemma mix_mild (ha : mild a) (hb : mild b) (ht : 0 ≤ t) : mild (mix a b t) :=
  ha.add (hb.scale ht)

lemma mix_abs (ha : mild a) (hb : mild b) (ht : |s| ≤ t) (x : Space d) :
    |mix a b s x| ≤ mix a b t x := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (ha.nn _),abs_mul,abs_of_nonneg (hb.nn _)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (hb.nn _))

def contact (f b : Space d → ℝ) (Y : Fin n → Space d) :=
  ∑ j, effect f b (Y j)

lemma contact_nn (hf : Repulsive f) (hb : mild b) (Y : Fin n → Space d) :
    0 ≤ contact f b Y :=
  sum_nonneg fun _ _ => (effect_mild hf hb).nn _

def body (f b : Space d → ℝ) (x : Space d) (k : ℕ) (v : Fin n → Space d → ℝ)
    (Y : Fin n → Space d) :=
  pinnedK f x Y * (∏ j, v j (Y j)) * contact f b Y ^ k

lemma body_meas (hf : Repulsive f) (hb : mild b) {v : Fin n → Space d → ℝ}
    (hv : ∀ i, Measurable (v i)) (x : Space d) (k : ℕ) :
    Measurable (body f b x k v) :=
  ((k_meas hf x n).mul (Finset.measurable_prod _ fun j _ => (hv j).comp
    (measurable_pi_apply j))).mul ((Finset.measurable_sum _ fun j _ =>
      (effect_mild hf hb).meas.comp (measurable_pi_apply j)).pow_const k)

lemma body_nn (hf : Repulsive f) (hb : mild b) {v : Fin n → Space d → ℝ}
    (hv : ∀ i, mild (v i)) (x : Space d) (k : ℕ) (Y : Fin n → Space d) :
    0 ≤ body f b x k v Y :=
  mul_nonneg (mul_nonneg (k_nonneg hf x Y) (prod_nonneg fun j _ => (hv j).nn _))
    (pow_nonneg (contact_nn hf hb Y) k)

lemma body_int (hf : Repulsive f) (hb : mild b) {v : Fin n → Space d → ℝ}
    (hv : ∀ i, mild (v i)) (x : Space d) (k : ℕ) :
    Integrable (body f b x k v) := by
  obtain ⟨C,_,hc⟩ := (effect_mild hf hb).ub
  have hm : Measurable (fun Y : Fin n → Space d => contact f b Y ^ k) :=
    (Finset.measurable_sum _ fun j _ =>
      (effect_mild hf hb).meas.comp (measurable_pi_apply j)).pow_const k
  refine (k_mixed_int hf hv x).mul_bdd hm.aestronglyMeasurable
    (c:=((n:ℝ)*C)^k) (.of_forall fun Y => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (contact_nn hf hb Y) k)]
  refine pow_le_pow_left₀ (contact_nn hf hb Y) ?_ k
  exact (sum_le_sum fun i _ => hc (Y i)).trans_eq (by simp)

def level (f b : Space d → ℝ) (x : Space d) (n k : ℕ) (v : Space d → ℝ) :=
  (∫ Y : Fin n → Space d, body f b x k (fun _ => v) Y) / n.factorial

lemma level_nn (hf : Repulsive f) (hb : mild b) (hv : mild v) (x : Space d) (n k : ℕ) :
    0 ≤ level f b x n k v :=
  div_nonneg (integral_nonneg (body_nn hf hb (fun _ => hv) x k)) (by positivity)

def mark (v b : Space d → ℝ) (i j : Fin n) : Space d → ℝ := if i = j then b else v

lemma mark_mild (hv : mild v) (hb : mild b) (i j : Fin n) : mild (mark v b i j) := by
  unfold mark
  split <;> assumption

lemma mark_bound (hf : Repulsive f) (ha : mild a) (hb : mild b) (ht : |s| ≤ t)
    (x : Space d) (k : ℕ) (i : Fin n) (Y : Fin n → Space d) :
    |body f b x k (mark (mix a b s) b i) Y| ≤ body f b x k (mark (mix a b t) b i) Y := by
  rw [body,body,abs_mul,abs_mul,abs_prod,abs_of_nonneg (k_nonneg hf x Y),
    abs_of_nonneg (pow_nonneg (contact_nn hf hb Y) k)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (prod_le_prod₀
    (fun _ _ => abs_nonneg _) (fun j _ => ?_)) (k_nonneg hf x Y))
    (pow_nonneg (contact_nn hf hb Y) k)
  unfold mark
  split_ifs
  · exact (abs_of_nonneg (hb.nn _)).le
  exact mix_abs ha hb ht _

lemma mark_eqn (f v b : Space d → ℝ) (x : Space d) (k : ℕ)
    (i : Fin n) (Y : Fin n → Space d) :
    body f b x k (mark v b i) Y = pinnedK f x Y * ((∏ j ∈ univ.erase i, v (Y j)) *
      b (Y i)) * contact f b Y ^ k := by
  rw [body,← prod_erase_mul _ _ (mem_univ i)]
  simp only [mark,ite_true]
  congr 3
  exact prod_congr rfl fun _ hj => by rw [ite_eq_right (mem_erase.mp hj).1.symm]

lemma body_deriv (f a b : Space d → ℝ) (x : Space d) (k : ℕ)
    (Y : Fin n → Space d) (t : ℝ) :
    HasDerivAt (fun s => body f b x k (fun _ => mix a b s) Y)
      (∑ i, body f b x k (mark (mix a b t) b i) Y) t := by
  simp only [mark_eqn,← sum_mul,← mul_sum]
  have hd := HasDerivAt.fun_finsetProd (u:=univ) (f:=fun i s => mix a b s (Y i))
    (f':=fun i => b (Y i)) (fun i _ => by
      simpa only [mix,one_mul] using!
        ((hasDerivAt_id' t).mul_const (b (Y i))).const_add (a (Y i)))
  simp only [smul_eq_mul] at hd
  exact (hd.const_mul _).mul_const _

def slope (f a b : Space d → ℝ) (x : Space d) (n k : ℕ) (t : ℝ) :=
  (∑ i : Fin n, ∫ Y, body f b x k (mark (mix a b t) b i) Y) / n.factorial

lemma level_deriv (hf : Repulsive f) (ha : mild a) (hb : mild b) (x : Space d) (n k : ℕ)
    (ht : 0 ≤ t) :
    HasDerivAt (fun s => level f b x n k (mix a b s)) (slope f a b x n k t) t := by
  have hn : Set.Icc (-(t+1)) (t+1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hl := mix_mild ha hb ht
  have hu := mix_mild ha hb (show 0 ≤ t+1 by positivity)
  unfold level slope
  apply HasDerivAt.div_const
  rw [← integral_finsetSum _ (fun i _ => body_int hf hb (mark_mild hl hb i) x k)]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun s Y => body f b x k (fun _ => mix a b s) Y)
    (F':=fun s Y => ∑ i : Fin n, body f b x k (mark (mix a b s) b i) Y)
    (bound:=fun Y => ∑ i : Fin n, body f b x k (mark (mix a b (t+1)) b i) Y) hn
    (.of_forall fun s => (body_meas hf hb (fun _ => ha.meas.add
      (measurable_const.mul hb.meas)) x k).aestronglyMeasurable)
    (body_int hf hb (fun _ => hl) x k)
    (Finset.measurable_sum _ (fun i _ => body_meas hf hb
      (fun j => (mark_mild hl hb i j).meas) x k)).aestronglyMeasurable
    (.of_forall fun Y s hs => ?_)
    (integrable_finsetSum _ fun i _ => body_int hf hb (mark_mild hu hb i) x k)
    (.of_forall fun Y s _ => body_deriv f a b x k Y s)).2
  rw [Real.norm_eq_abs]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    mark_bound hf ha hb (abs_le.mpr hs) x k i Y)

end Donation

end
end MayerRatios.Front
