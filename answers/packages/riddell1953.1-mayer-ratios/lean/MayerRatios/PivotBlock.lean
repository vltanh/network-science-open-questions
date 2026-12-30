module

public import MayerRatios.Pivot

@[expose] public section

namespace MayerRatios.Variation

open Filter Topology Finset MeasureTheory Test Graft
open scoped Classical
noncomputable section

namespace PivotBlock

variable {d : ℕ} {ι : Type} {f h : Space d → ℝ}

/-- Alter only the contact weight for the root bond at b. -/
def adjust (f h : Space d → ℝ) (b z : Space d) :=
  if z = b then (f b - h b) / f b else 1

lemma contact (hs : ∀ z, f z = 0 → h z = 0) (b : Space d) :
    f b * adjust f h b b = f b - h b := by
  rw [adjust,ite_eq_left rfl]
  by_cases hb : f b = 0
  · simp [hb,hs b hb]
  exact mul_div_cancel₀ _ hb

lemma other (f h : Space d → ℝ) (x : Option ι → Space d)
    (hx : ∀ j, x (some j) ≠ x none) (a : Sym2 (Option (Option ι))) (ha : a ≠ edge ι) :
    edgeWeight f (adjust f h (x none)) x a = bondFactor f x a := by
  suffices rootFactor (adjust f h (x none)) x a = 1 by rw [edgeWeight,this,mul_one]
  induction a using Sym2.inductionOn with
  | _ u v =>
    cases u with
    | none =>
      cases v with
      | none => exact Block.rootFactor_none_none _ _
      | some j =>
        cases j with
        | none => exact (ha rfl).elim
        | some i => rw [Block.rootFactor_none_some,adjust,ite_eq_right (hx i)]
    | some j =>
      cases v with
      | none =>
        cases j with
        | none => exact (ha Sym2.eq_swap).elim
        | some i => rw [Block.rootFactor_some_none,adjust,ite_eq_right (hx i)]
      | some k => exact Block.rootFactor_some_some _ _ _ _

lemma marked (hf : Repulsive f) (he : ∀ z, h (-z) = h z)
    (hs : ∀ z, f z = 0 → h z = 0) (x : Option ι → Space d) :
    edgeWeight f (adjust f h (x none)) x (edge ι) =
      bondFactor f x (edge ι) - bondFactor h x (edge ι) := by
  rw [edge,Block.edgeWeight_none_some hf,contact hs,bondFactor_mk hf.even,bondFactor_mk he]
  simp [pinned,hf.even,he]
  ring

variable [Fintype ι]

lemma difference (hf : Repulsive f) (he : ∀ z, h (-z) = h z)
    (hs : ∀ z, f z = 0 → h z = 0) (x : Option ι → Space d)
    (hx : ∀ j, x (some j) ≠ x none) :
    pivot f h (edge ι) x =
      kernel f (fun _ => 1) x - kernel f (adjust f h (x none)) x := by
  rw [pivot,constant,connectedKernel,kernel,← mul_sub,← sum_sub_distrib]
  refine congrArg (_ * ·) (sum_congr rfl fun G _ => ?_)
  rw [graphKernel]
  by_cases hg : edge ι ∈ G.edgeFinset
  · have hr : (∏ a ∈ G.edgeFinset.erase (edge ι), edgeWeight f (adjust f h (x none)) x a) =
        ∏ a ∈ G.edgeFinset.erase (edge ι), bondFactor f x a :=
      prod_congr rfl fun a ha => other f h x hx a (mem_erase.mp ha).1
    rw [ite_eq_left hg,← mul_prod_erase _ (bondFactor f x) hg,
      ← mul_prod_erase _ (edgeWeight f (adjust f h (x none)) x) hg,hr,marked hf he hs,
      ← sub_mul,sub_sub_cancel]
    congr 3
    exact Subsingleton.elim _ _
  rw [ite_eq_right hg,eq_comm,sub_eq_zero]
  refine prod_congr rfl fun a ha => (other f h x hx a ?_).symm
  exact fun heq => hg (heq ▸ ha)

lemma unchanged (f h : Space d → ℝ) (b : Space d) (x : ι → Space d)
    (hx : ∀ j, x j ≠ b) :
    kernel f (adjust f h b) x = kernel f (fun _ => 1) x := by
  have hr (a : Sym2 (Option ι)) : rootFactor (adjust f h b) x a = 1 := by
    induction a using Sym2.inductionOn with
    | _ u v =>
      cases u <;> cases v <;> simp only [Block.rootFactor_none_none,Block.rootFactor_none_some,
        Block.rootFactor_some_none,Block.rootFactor_some_some,adjust,ite_eq_right (hx _)]
  rw [constant]
  simp only [kernel,connectedKernel,graphKernel,edgeWeight,hr,mul_one]

/-- Weight on the component of the distinguished site once the root has been removed. -/
def markedBlock (f h : Space d → ℝ) (x : Option ι → Space d) :=
  kernel f (fun _ => 1) (fun j => x (some j) - x none) *
    (h (x none) * ∏ j, (1 - f (x (some j))))

lemma block_difference (hs : ∀ z, f z = 0 → h z = 0)
    (x : Option ι → Space d) (hx : ∀ j, x (some j) ≠ x none) :
    block f (fun _ => 1) x - block f (adjust f h (x none)) x = markedBlock f h x := by
  have he (j) : adjust f h (x none) (x (some j)) = 1 := ite_eq_right (hx j)
  rw [block_as,block_as,← mul_sub,markedBlock]
  congr 1
  simp only [hit,Fintype.prod_option,contact hs,he,mul_one]
  ring

def part (f h : Space d → ℝ) (s : Finset ι) (x : Option ι → Space d) :=
  markedBlock f h (first s x) * kernel f (fun _ => 1) (rest s x)

lemma split_pivot (hf : Repulsive f) (he : ∀ z, h (-z) = h z)
    (hs : ∀ z, f z = 0 → h z = 0) (x : Option ι → Space d)
    (hx : ∀ j, x (some j) ≠ x none) :
    pivot f h (edge ι) x = ∑ s : Finset ι, part f h s x := by
  rw [difference hf he hs x hx,decomposition hf,decomposition hf,← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  have h₁ (j : Branch s) : first s x (some j) ≠ first s x none := hx j.val
  have h₂ (j : Trunk s) : rest s x j ≠ x none := hx j.val
  rw [unchanged f h (x none) (rest s x) h₂,← sub_mul,part,← block_difference hs _ h₁]
  rfl

lemma marked_meas (hf : Repulsive f) (hh : Measurable h) :
    Measurable (markedBlock (ι := ι) f h) := by
  refine ((kernel_meas hf unit_gate).comp (Measurable.of_eval fun j => ?_)).mul
    ((hh.comp (measurable_pi_apply none)).mul (Finset.measurable_prod _ fun j _ => ?_))
  · exact (measurable_pi_apply _).sub (measurable_pi_apply _)
  exact measurable_const.sub (hf.meas.comp (measurable_pi_apply _))

lemma marked_translate (f h : Space d → ℝ) (x : ι → Space d) (b : Space d) :
    markedBlock f h (translate x b) = Away.Weighted.pinnedKernel f b x * h b := by
  simp [markedBlock,translate,pinned,Away.Weighted.pinnedKernel,Away.background]
  ring

lemma marked_int (ι : Type) [Fintype ι] (hf : Repulsive f)
    (hh : Measurable h) (hi : Integrable h volume) (hp : ∀ z, 0 ≤ h z) :
    let k := Fintype.card ι
    Integrable (markedBlock (ι := ι) f h) volume ∧
    (∫ y : Option ι → Space d, markedBlock f h y) =
      mass f ^ k * (k.factorial * ∫ b, h b * Away.avoid f b k) := by
  intro k
  have he := translate_preserves ι d
  have hm := marked_meas (ι := ι) hf hh
  have ht : Integrable (fun z : (ι → Space d) × Space d =>
      markedBlock f h (translate z.1 z.2)) (volume.prod volume) := by
    refine ((kernel_integral ι hf unit_gate).1.mul_prod hi).mono_nonneg
      (hm.comp he.measurable).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
        (Eventually.of_forall fun z => ?_)
    · rw [marked_translate]
      exact mul_nonneg (Away.Weighted.kernel_range hf z.2 z.1).1 (hp z.2)
    rw [marked_translate]
    exact mul_le_mul_of_nonneg_right (Away.Weighted.kernel_range hf z.2 z.1).2 (hp z.2)
  refine ⟨(he.integrable_comp hm.aestronglyMeasurable).mp ht,?_⟩
  conv_lhs =>
    rw [← he.map_eq,integral_map he.measurable.aemeasurable hm.aestronglyMeasurable]
  refine (integral_prod_symm _ ht).trans ?_
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  simp only [marked_translate,integral_mul_const,Away.Weighted.norm_avoid _ hf,k]
  ring

lemma part_as (f h : Space d → ℝ) (s : Finset ι) :
    part f h s ∘ Test.partition s d =
      fun z => markedBlock f h z.1 * kernel f (fun _ => 1) z.2 := by
  funext z
  have h₀ (j) := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Space d) (labels s)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ => Space d)).symm z) j
  have h₁ : first s (Test.partition s d z) = z.1 := funext fun j => h₀ (Sum.inl j)
  have h₂ : rest s (Test.partition s d z) = z.2 := funext fun j => h₀ (Sum.inr j)
  rw [Function.comp_apply,part,h₁,h₂]

lemma part_int (hf : Repulsive f) (hh : Measurable h) (hi : Integrable h volume)
    (hp : ∀ z, 0 ≤ h z) (s : Finset ι) :
    Integrable (part f h s) volume ∧
    (∫ x, part f h s x) =
      (∫ y : Option (Branch s) → Space d, markedBlock f h y) *
        ∫ z : Trunk s → Space d, kernel f (fun _ => 1) z := by
  have he := part_preserves s d
  have hm := (Test.partition s d).measurableEmbedding
  rw [← he.integrable_comp_emb hm,part_as,← he.integral_comp hm]
  refine ⟨(marked_int _ hf hh hi hp).1.mul_prod (kernel_integral _ hf unit_gate).1,?_⟩
  change (∫ z, (part f h s ∘ Test.partition s d) z ∂volume.prod volume) = _
  rw [part_as,integral_prod_mul]

lemma sum_parts (hf : Repulsive f) (hh : Measurable h) (hi : Integrable h volume)
    (hp : ∀ z, 0 ≤ h z) (n k : ℕ) (hn : Fintype.card ι = n) (hk : k ≤ n) :
    ∑ s ∈ powersetCard k (univ : Finset ι), (∫ x, part f h s x) =
      n.factorial * ((mass f ^ k * ∫ b, h b * Away.avoid f b k) * raw f (n-k)) := by
  have ht (s : Finset ι) (hs : s ∈ powersetCard k univ) :
      (∫ x, part f h s x) =
        mass f ^ k * (k.factorial * ∫ b, h b * Away.avoid f b k) *
        (mass f ^ (n-k) * ((n-k).factorial * rooted f (n-k))) := by
    have hl := branch_card (⟨s,hs⟩ : Labels ι k)
    have hr := trunk_card (⟨s,hs⟩ : Labels ι k) hn
    simp only at hl hr
    rw [(part_int hf hh hi hp s).2,(marked_int _ hf hh hi hp).2,norm_kernel _ hf unit_gate,
      hl,hr,gated_one]
  have hc : (n.choose k:ℝ)*k.factorial*(n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  rw [sum_congr rfl ht,sum_const,nsmul_eq_mul,card_powersetCard,card_univ,hn,← hc,raw]
  ring

end PivotBlock

open PivotBlock

/-- Differentiate the contact at the marked site, then integrate the resulting components. -/
theorem pivot_integral {d : ℕ} (hd : 0 < d) {f h : Space d → ℝ}
    (hf : Repulsive f) (hh : Measurable h) (hi : Integrable h volume)
    (hp : ∀ x, 0 ≤ h x) (he : ∀ x, h (-x) = h x)
    (hs : ∀ x, f x = 0 → h x = 0) (n : ℕ) :
    (∫ x, pivot f h (edge (Fin n)) x) = n.factorial *
      convolution (fun k => mass f ^ k * ∫ b, h b * Away.avoid f b k) (raw f) n := by
  have ha : ∀ᵐ x : Option (Fin n) → Space d,
      pivot f h (edge (Fin n)) x = ∑ s : Finset (Fin n), part f h s x := by
    filter_upwards [ShiftRoot.coordinate_distinct (Option (Fin n)) ⟨0,hd⟩] with x hx
    refine split_pivot hf he hs x fun j hj => ?_
    have heq : (some (some j) : Option (Option (Fin n))) = some none :=
      hx (congrFun hj ⟨0,hd⟩)
    simp at heq
  rw [integral_congr_ae ha,integral_finsetSum _ (fun s _ => (part_int hf hh hi hp s).1),
    ← powerset_univ,sum_powerset,card_univ,Fintype.card_fin,convolution,mul_sum]
  exact sum_congr rfl fun k hk =>
    sum_parts hf hh hi hp n k (Fintype.card_fin n) (Nat.le_of_lt_succ (mem_range.mp hk))

end
end MayerRatios.Variation
