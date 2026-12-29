module

public import FiberBound.VTrace
public import FiberBound.VEstimate

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

namespace Marginal

open Label Phase Period

variable {A H G I Ω : Type} [Group G] {B : Window A} {n : ℕ} [NeZero n]
  {R : Site A H → Site A H → Prop} {e : G ≃ Site A H} {S : Finset G}
  {q : I → G} {T : H → I → Slot B H}

lemma pull_pattern (hT : table e q T) (h : H) (C : Site A H → Finset (Site A H)) :
    pattern (e ∘ q) (pullCells (chart e h) C) = pattern (site ∘ T h) C := by
  funext i j
  rw [pattern,pattern,decide_eq_decide,pullCells,mem_map_equiv,Equiv.symm_symm]
  simp only [Function.comp_apply,sample hT,chart]

variable [Fintype H] [Fintype A]

lemma error_bit [Fact (1 < n)] (hb : covers R B) (M : Model B H Ω n)
    (T : H → I → Slot B H) (h : H) (o : Shape I) (ω : Ω) :
    |bit (coded T (M.tag ω) h = o) - bit (pattern (site ∘ T h) (M.partition ω) = o)| ≤
      ∑ i, bit (M.ring ω i) := by
  by_cases hr : ∀ i, ¬ M.ring ω i
  · rw [M.pattern_eq hb ω hr T h,sub_self,abs_zero]
    exact sum_nonneg fun _ _ => bit_nn _
  push Not at hr
  obtain ⟨i,hi⟩ := hr
  apply LE.le.trans _ (single_le_sum (f := fun i => bit (M.ring ω i))
      (fun _ _ => bit_nn _) (mem_univ i))
  simp only [bit,ite_eq_left hi]
  split <;> split <;> norm_num

variable [Fintype Ω] [Nonempty Ω] [Nonempty H]

def observe (T : H → I → Slot B H) (M : Model B H Ω n) (o : Shape I) : ℝ :=
  (∑ h, ∑ ω, bit (pattern (site ∘ T h) (M.partition ω) = o)) /
    (Fintype.card H * (Fintype.card Ω:ℝ))

lemma observe_mem (he : treeChart R e S) (hT : table e q T) (M : Model B H Ω n) :
    observe T M ∈ finiteLaws e q := by
  let D := fun p : H × Ω => pullCells (chart e p.1) (M.partition p.2)
  refine ⟨H × Ω,inferInstance,D,inferInstance,fun p =>
    pullCells_valid _ (M.partition_cells p.2),induce he M.partition M.partition_shift,?_⟩
  intro o
  rw [observe,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type]
  simp only [D,pull_pattern hT,bit]


lemma compare [Fact (1 < n)] (hb : covers R B)
    (M : Model B H (Lift Ω B H n) n) (hc : M.clock = Prod.snd)
    (w : Tag B H → ℚ) (U : Ω → Tag B H) (hU : M.tag = U ∘ Prod.fst)
    (h : ∀ f : Tag B H → ℝ, (∑ x, f (U x)) =
      (Fintype.card Ω:ℝ) * ∑ s, (w s:ℝ) * f s)
    (T : H → I → Slot B H) (o : Shape I) :
    dist (readout T (fun s => w s) o) (observe T M o) ≤
      (Fintype.card (Alarm B H):ℝ) / n := by
  have hs : readout T (fun s => w s) o = (∑ j, ∑ ω, bit (coded T (M.tag ω) j = o)) /
      (Fintype.card H * (Fintype.card (Lift Ω B H n):ℝ)) := by
    rw [expand,sum_congr rfl (fun j _ => lifted_sum
      (fun t => bit (coded T t j = o)) M w U hU h),← mul_sum]
    field_simp
  rw [hs,observe,Real.dist_eq,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < Fintype.card H * (Fintype.card (Lift Ω B H n):ℝ)),
    ← sum_sub_distrib]
  have hle : ∀ j : H, |(∑ ω, bit (coded T (M.tag ω) j = o)) -
      ∑ ω, bit (pattern (site ∘ T j) (M.partition ω) = o)| ≤
      Fintype.card (Alarm B H) * ((Fintype.card (Lift Ω B H n):ℝ) / n) := by
    intro j
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum fun ω _ => error_bit hb M T j o ω).trans
    rw [sum_comm]
    simp only [alarm_sum M hc,sum_const,card_univ,nsmul_eq_mul,le_refl]
  refine (div_le_iff₀ (by positivity)).mpr ?_
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun j _ => hle j).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)


omit [Nonempty H] in
lemma approximate [Fintype I] (he : treeChart R e S) (hb : covers R B) (hT : table e q T)
    (w : Tag B H → ℚ) (p : A → Tag B H → Tag B H → ℚ)
    (hp : balanced (fun s => (w s:ℝ)) (fun a s t => (p a s t:ℝ))) :
    readout T (fun s => w s) ∈ closure (finiteLaws e q) := by
  let _ : Nonempty H := ⟨(e 1).2⟩
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨n,hn,hlt⟩ := tolerance (Fintype.card (Alarm B H)) ε hε
  let _ : Fact (1 < n) := ⟨hn⟩
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨Δ,f,hΔ,U,M,ht,hc,hU⟩ := realize n w p hp
  refine ⟨_,observe_mem he hT M,(dist_pi_lt_iff hε).mpr fun o => ?_⟩
  exact (compare hb M hc w U ht hU T o).trans_lt hlt

end Marginal

end Virtual

end FiberBound
