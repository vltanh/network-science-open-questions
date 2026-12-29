module

public import FiberBound.CubicCount
public import FiberBound.General

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Cubic

namespace Cost

open Cubic.Count MeasureTheory

def ticket (m : ℕ) : ℝ := Count.budget m / m

def pay (K : Finset Corner) (v : Corner) : ℝ := ticket #(seats K v.1)

lemma pay_bound : ∃ b, ∀ K v, ‖pay K v‖ ≤ b := by
  obtain ⟨b,hb⟩ := ((Set.finite_Iic (Fintype.card Seat)).image
    (fun n => ‖ticket n‖)).bddAbove
  exact ⟨b,fun K v => hb ⟨#(seats K v.1),card_le_univ _,rfl⟩⟩

lemma cell_pay (K : Finset Corner) :
    ∑ v ∈ K, induced joined K v ≤ ∑ v ∈ K, pay K v := by
  apply (cost_bound K).trans_eq
  rw [split_fibers]
  refine sum_congr rfl fun x hx => ?_
  have hm : (0:ℝ) < #(seats K x) := by exact_mod_cast card_pos.mpr (mem_base.mp hx)
  simp only [pay,sum_const,nsmul_eq_mul,ticket]
  exact (mul_div_cancel₀ _ hm.ne').symm

lemma per_fiber {ι : Type} (J : Finset ι) (m : ι → ℕ) (h : ∑ i ∈ J, m i = 10) :
    ∑ i ∈ J, Count.budget (m i) ≤ 24 := by
  have hi : 4 * ∑ i ∈ J, (m i / 4) ≤ 10 := by
    rw [mul_sum,← h]
    exact sum_le_sum fun i _ => Nat.mul_div_le _ _
  have hk : (∑ i ∈ J, ((m i / 4 : ℕ):ℝ)) ≤ 2 := by
    rw [← Nat.cast_sum]
    exact_mod_cast (show ∑ i ∈ J, (m i / 4) ≤ 2 by omega)
  unfold Count.budget
  rw [← mul_sum,sum_add_distrib,← Nat.cast_sum,h]
  linarith

lemma pack {c : Corner → Finset Corner} (hc : cells c) :
    ∑ a, pay (c (1,a)) (1,a) ≤ 24 := by
  let C := fun a => c (1,a)
  let S := univ.image C
  have mem (a : Seat) (_ : a ∈ univ) : C a ∈ S := mem_image_of_mem _ (mem_univ _)
  have partEq (K : Finset Corner) (hK : K ∈ S) :
      univ.filter (fun a => C a = K) = seats K 1 := by
    obtain ⟨b,_,rfl⟩ := mem_image.mp hK
    ext a
    rw [mem_seats,mem_filter]
    refine ⟨fun h => ?_,fun h => ⟨mem_univ _,hc.2 _ _ h⟩⟩
    rw [← h.2]
    exact hc.1 _
  have hm (K) (hK : K ∈ S) : 0 < #(seats K 1) := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hK
    exact card_pos.mpr ⟨a,mem_seats.mpr (hc.1 _)⟩
  have ht : ∑ K ∈ S, #(seats K 1) = 10 := by
    have h := sum_fiberwise_of_maps_to mem (fun _ => (1:ℕ))
    refine Eq.trans ?_ (h.trans (by simp [Seat]))
    exact sum_congr rfl fun K hK => by simp [partEq K hK]
  refine LE.le.trans (le_of_eq ?_) (per_fiber S (fun K => #(seats K 1)) ht)
  rw [← sum_fiberwise_of_maps_to mem]
  refine sum_congr rfl fun K hK => ?_
  calc
    _ = ∑ _ ∈ seats K 1, ticket #(seats K 1) := by
      rw [← partEq K hK]
      refine sum_congr rfl fun a ha => ?_
      change ticket #(seats (C a) 1) = _
      rw [(mem_filter.mp ha).2,partEq K hK]
    _ = _ := by
      have hpos : (0:ℝ) < #(seats K 1) := by exact_mod_cast hm K hK
      rw [sum_const,nsmul_eq_mul,ticket]
      exact mul_div_cancel₀ _ hpos.ne'


lemma pay_shift (x : TreeNode) (K : Finset Corner) (v : Corner) :
    pay (K.map (shift x).toEmbedding) (shift x v) = pay K v := by
  have hs : seats (K.map (shift x).toEmbedding) (shift x v).1 = seats K v.1 := by
    ext a
    rw [mem_seats,mem_seats]
    change shift x (v.1,a) ∈ K.map (shift x).toEmbedding ↔ _
    simp only [Finset.mem_map_equiv,Equiv.symm_apply_apply]
  simp only [pay,hs]

lemma law_upper {G : Type} [Group G] {e : G ≃ Corner} {S : Finset G}
    (he : decagonChart e S) : (12/5:ℝ) ∈ upperBounds (lawScores joined e) := by
  rintro _ ⟨Ω,m,μ,C,hμ,hc,hr,hs,rfl⟩
  let _ : Countable TreeNode := base_countable Direction
  have hs' : stable μ C := by
    intro x
    obtain ⟨g,hg⟩ := he.2 x
    rw [← hg]
    exact hs g
  have hro : readable C := hr
  let f := fun K v => pay K v - induced joined K v
  obtain ⟨b,hb⟩ := pay_bound
  have hf : ∀ K v, v ∈ K → ‖f K v‖ ≤ b + (S.card:ℝ) :=
    fun K v _ => (norm_sub_le _ _).trans (add_le_add (hb K v) (he.1.bound K v))
  have hshift : ∀ x K v, f (K.map (shift x).toEmbedding) (shift x v) = f K v := by
    intro x K v
    unfold f
    rw [pay_shift]
    obtain ⟨g,hg⟩ := he.2 x
    rw [← hg,induced_map _ (he.1.move_iff _)]
  have hpos : 0 ≤ ∑ a : Seat, ∫ ω, f (C ω (1,a)) (1,a) ∂μ := by
    rw [average_fiber hc hro hs' f hshift _ hf]
    refine sum_nonneg fun a _ => integral_nonneg fun ω => ?_
    rw [meanCell]
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    unfold f
    rw [sum_sub_distrib]
    exact sub_nonneg.mpr (cell_pay _)
  have ints (a : Seat) : Integrable (fun ω => pay (C ω (1,a)) (1,a)) μ :=
    hro.int _ (fun K => pay K (1,a)) b (fun _ => hb _ _)
  have hi (a : Seat) : Integrable (fun ω => induced joined (C ω (1,a)) (1,a)) μ :=
    hro.int _ (fun K => induced joined K (1,a)) _ (fun _ => he.1.bound _ _)
  have hsum (a : Seat) : (∫ ω, f (C ω (1,a)) (1,a) ∂μ) =
      (∫ ω, pay (C ω (1,a)) (1,a) ∂μ) -
      (∫ ω, induced joined (C ω (1,a)) (1,a) ∂μ) := integral_sub (ints a) (hi a)
  simp_rw [hsum] at hpos
  rw [sum_sub_distrib,sub_nonneg] at hpos
  have hdeg (a : Seat) : (∫ ω, induced joined (C ω (1,a)) (1,a) ∂μ) =
      (∫ ω, induced joined (C ω (e 1)) (e 1) ∂μ) := by
    let g := e.symm (1,a)
    have hg : move e g (e 1) = (1,a) := by simp [move_apply,g]
    obtain ⟨τ,hτ,h⟩ := hs g
    rw [← hτ.integral_comp' (fun ω => induced joined (C ω (1,a)) (1,a))]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    dsimp only
    rw [← hg,h,induced_map _ (he.1.move_iff g)]
  simp_rw [hdeg] at hpos
  rw [sum_const,card_univ,nsmul_eq_mul,← integral_finsetSum _ (fun a _ => ints a)] at hpos
  have ht := integral_mono (integrable_finsetSum _ (fun a _ => ints a))
    (integrable_const (μ := μ) (24:ℝ)) (fun ω => pack (hc ω))
  have hm := hpos.trans ht
  simp [Seat] at hm
  linarith

end Cost

end Cubic

end FiberBound
