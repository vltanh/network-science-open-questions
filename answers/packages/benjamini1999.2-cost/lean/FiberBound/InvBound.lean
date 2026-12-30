module

public import FiberBound.Transport

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open MeasureTheory
variable {H : Type} [Fintype H]

def price (k m : ℕ) : ℝ := 2 * budget k (k/(k+1:ℝ)) m / m

def allowance (k : ℕ) (K : Finset (Vertex H)) (v : Vertex H) : ℝ :=
  price k (size K v.1)

lemma allowance_cell (K : Finset (Vertex H)) (hne : K.Nonempty)
    (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1) :
    0 < ∑ v ∈ K, (allowance k K v - inside K v) := by
  rw [sum_sub_distrib, sub_pos]
  have hu : (k:ℝ)/(k+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  apply (budget_bound K hne k hk hH _ (by positivity) hu).trans_eq
  rw [sum_slices, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have hm : 0 < (size K x : ℝ) := by exact_mod_cast mem_support.mp hx
  simp only [allowance, sum_const, nsmul_eq_mul, price]
  change _ = (size K x : ℝ) * _
  exact (mul_div_cancel₀ _ hm.ne').symm

lemma allowance_partition {c : Vertex H → Finset (Vertex H)} (hc : cells c)
    (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1) :
    ∑ a, allowance k (c (1,a)) (1,a) ≤ 2 * packed k := by
  let C := fun a => c (1,a)
  let S := univ.image C
  have mem (a : H) (_ : a ∈ univ) : C a ∈ S := mem_image_of_mem _ (mem_univ _)
  have partEq (K : Finset (Vertex H)) (hK : K ∈ S) :
      univ.filter (fun a => C a = K) = slice K 1 := by
    obtain ⟨b,_,rfl⟩ := mem_image.mp hK
    ext a
    rw [mem_slice,mem_filter]
    refine ⟨fun h => ?_, fun h => ⟨mem_univ _,hc.2 _ _ h⟩⟩
    rw [← h.2]
    exact hc.1 _
  have hm : ∀ K ∈ S, 0 < size K 1 := by
    intro K hK
    obtain ⟨a,_,rfl⟩ := mem_image.mp hK
    exact card_pos.mpr ⟨a,mem_slice.mpr (hc.1 _)⟩
  have ht : ∑ K ∈ S, size K 1 = k+1 := by
    have h := sum_fiberwise_of_maps_to mem (fun _ => (1:ℕ))
    refine Eq.trans ?_ (h.trans (by simp [hH]))
    exact sum_congr rfl fun K hK => by simp [partEq K hK, size]
  have hu := partition S k (fun K => size K 1) hk hm ht
  refine LE.le.trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 2 by norm_num))
  rw [← sum_fiberwise_of_maps_to mem, mul_sum]
  refine sum_congr rfl fun K hK => ?_
  calc
    _ = ∑ _ ∈ slice K 1, price k (size K 1) := by
      rw [← partEq K hK]
      refine sum_congr rfl fun a ha => ?_
      change price k (size (C a) 1) = _
      rw [(mem_filter.mp ha).2]
    _ = _ := by
      have hpos : (0:ℝ) < size K 1 := by exact_mod_cast hm K hK
      rw [sum_const, nsmul_eq_mul,price]
      exact mul_div_cancel₀ _ hpos.ne'

lemma allowance_shift (k : ℕ) (x : Base H) (K : Finset (Vertex H)) (v : Vertex H) :
    allowance k (K.map (shift x).toEmbedding) (shift x v) = allowance k K v := by
  have hs : slice (K.map (shift x).toEmbedding) (shift x v).1 = slice K v.1 := by
    ext a
    rw [mem_slice,mem_slice]
    change shift x (v.1,a) ∈ K.map (shift x).toEmbedding ↔ _
    simp only [Finset.mem_map_equiv,Equiv.symm_apply_apply]
  simp only [allowance,size,hs]

lemma prices_bounded (H : Type) [Fintype H] (k : ℕ) :
    ∃ b, ∀ (K : Finset (Vertex H)) (v : Vertex H), ‖allowance k K v‖ ≤ b := by
  obtain ⟨b,hb⟩ := ((Set.finite_Iic (Fintype.card H)).image
    (fun n => ‖price k n‖)).bddAbove
  exact ⟨b,fun K v => hb ⟨size K v.1,card_le_univ _, rfl⟩⟩

lemma degree_bounded (H : Type) [Fintype H] (k : ℕ) (hH : Fintype.card H = k+1)
    (K : Finset (Vertex H)) (v : Vertex H) :
    ‖inside K v‖ ≤ (Fintype.card H : ℝ) * k := by
  obtain ⟨x,a⟩ := v
  rw [Real.norm_of_nonneg (by unfold inside induced; positivity), inside_formula]
  have h := sum_le_card_nsmul (univ : Finset H)
    (fun i => if a ≠ i then (width K (step i*x) i : ℝ) else 0) (k:ℝ) (by
      intro i _
      split
      · exact_mod_cast width_le K _ _ _ hH
      · positivity)
  rwa [card_univ,nsmul_eq_mul] at h

/-- Proposition 16 `prop:invariantUpper`.
Averaging the packed budget gives a strict bound on every invariant partition law. -/
theorem invariantUpper {H : Type} [Fintype H] {G : Type} [Group G]
    (e : G ≃ Vertex H) (S : Finset G) (he : presentation e S)
    (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1)
    (d : ℝ) (hd : d ∈ invariantMeans e) :
    d < 2 * packed k / (k+1) := by
  obtain ⟨Ω,m,μ,C,hμ,hc,hr,hs,rfl⟩ := hd
  change (∫ ω, inside (C ω (e 1)) (e 1) ∂μ) < _
  let : Countable (Base H) := base_countable H
  have hstable : stable μ C := by
    intro x
    obtain ⟨g,hg⟩ := he.2.2.2.2 x
    rw [← hg]
    exact hs g
  have hro : readable C := hr
  let f := fun (K : Finset (Vertex H)) v => allowance k K v - inside K v
  obtain ⟨b,hb⟩ := prices_bounded H k
  have hf : ∀ K v, v ∈ K → ‖f K v‖ ≤ b + (Fintype.card H : ℝ) * k :=
    fun K v _ => (norm_sub_le _ _).trans (add_le_add (hb K v) (degree_bounded H k hH K v))
  have hshift : ∀ x K v, f (K.map (shift x).toEmbedding) (shift x v) = f K v := by
    intro x K v
    unfold f
    rw [allowance_shift, inside_equiv _ (linked_shift x)]
  have : Nonempty H := Fintype.card_pos_iff.mp (by omega)
  have hpos := positive_fiber hc hro hstable f hshift _ hf
    (fun K hK => allowance_cell K hK k hk hH)
  have ints (a : H) : Integrable (fun ω => allowance k (C ω (1,a)) (1,a)) μ :=
    hro.int _ (fun K => allowance k K (1,a)) b (fun _ => hb _ _)
  have hi (a : H) : Integrable (fun ω => inside (C ω (1,a)) (1,a)) μ :=
    hro.int _ (fun K => inside K (1,a)) _ (fun _ => degree_bounded H k hH _ _)
  have hsum (a : H) : (∫ ω, f (C ω (1,a)) (1,a) ∂μ) =
      (∫ ω, allowance k (C ω (1,a)) (1,a) ∂μ) -
      (∫ ω, inside (C ω (1,a)) (1,a) ∂μ) := integral_sub (ints a) (hi a)
  simp_rw [hsum] at hpos
  rw [sum_sub_distrib, sub_pos] at hpos
  have hdeg (a : H) : (∫ ω, inside (C ω (1,a)) (1,a) ∂μ) =
      (∫ ω, inside (C ω (e 1)) (e 1) ∂μ) := by
    let g := e.symm (1,a)
    have hg : move e g (e 1) = (1,a) := by simp [move_apply,g]
    obtain ⟨τ,hτ,h⟩ := hs g
    rw [← hτ.integral_comp' (fun ω => inside (C ω (1,a)) (1,a))]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    dsimp only
    rw [← hg, h, inside_equiv _ (he.linked_move g)]
  simp_rw [hdeg] at hpos
  rw [sum_const,card_univ,nsmul_eq_mul,hH,Nat.cast_add,Nat.cast_one,mul_comm] at hpos
  rw [lt_div_iff₀ (by positivity)]
  refine hpos.trans_le ?_
  rw [← integral_finsetSum _ (fun a _ => ints a)]
  have ht := integral_mono (integrable_finsetSum _ (fun a _ => ints a))
    (integrable_const (μ := μ) (2 * packed k)) (fun ω => allowance_partition (hc ω) k hk hH)
  simpa using ht

end FiberBound
