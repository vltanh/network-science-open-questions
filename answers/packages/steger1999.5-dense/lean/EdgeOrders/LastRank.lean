module

public import EdgeOrders.Extremal
public import EdgeOrders.RankPaths

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

variable {V : Type} [LinearOrder V] [Fintype V]
variable {G : Finset (V × V)} {q t : ℕ} {L a z Z : ℝ}

theorem path_fraction (hg : simple G) (π : Fin G.card ≃ ↥G) (ht : t ∈ Ioc 0 G.card) :
    1 - blocked G (residualSet π t) / pairCount t =
      available G (residualSet π t) / pairCount t ∧
    0 < available G (residualSet π t) ∧ 0 < pairCount t := by
  have hs := residual_subset π t
  have hn : (residualSet π t).Nonempty :=
    card_pos.mp ((mem_Ioc.mp ht).1.trans_eq (residual_card π (mem_Ioc.mp ht).2).symm)
  have hb : 0 < pairCount t := by
    have ht' : (1:ℝ) ≤ t := Nat.one_le_cast.mpr (mem_Ioc.mp ht).1
    unfold pairCount
    exact mul_pos (by linarith) (by linarith)
  refine ⟨?_,available_pos hg hs hn,hb⟩
  have hh := pairPartition G _ hg hs
  rw [residual_card π (mem_Ioc.mp ht).2] at hh
  field_simp
  linarith

theorem large_path (hg : simple G) (π : Fin G.card ≃ ↥G) (hq : q ∈ Ioc 0 G.card)
    (h : L < pathLog G π q) :
    available G (residualSet π q) ≤ (q:ℝ)*spill q L := by
  obtain ⟨he,ha,hb⟩ := path_fraction hg π hq
  rw [pathLog,he] at h
  have hv := (div_lt_iff₀ hb).mp
    ((Real.log_lt_iff_lt_exp (div_pos ha hb)).mp (show
      Real.log (available G (residualSet π q) / pairCount q) < -L by linarith))
  refine hv.le.trans ?_
  unfold pairCount spill
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg (α:=ℝ) q))
  nlinarith [show 0 ≤ q*Real.exp (-L) by positivity]

def stopWeight (G : Finset (V × V)) (q : ℕ) (L : ℝ) (π : Fin G.card ≃ ↥G) : ℝ :=
  if L < pathLog G π q then cappedWeight G q L π else 0

theorem stop_exterior (G : Finset (V × V)) (q : ℕ) (L : ℝ) :
    exterior q (stopWeight G q L) := by
  intro π ρ h
  have hh (t : ℕ) (ht : q ≤ t) : pathLog G π t = pathLog G ρ t := by
    unfold pathLog
    rw [residual_eq π ρ t (fun i hi => h i (ht.trans hi))]
  have he : capped G q L π ↔ capped G q L ρ :=
    forall_congr' (fun t => forall_congr' fun ht => by rw [hh t (mem_Ioc.mp ht).1.le])
  have hs : (∑ t ∈ Ioc q G.card, pathLog G π t) = ∑ t ∈ Ioc q G.card, pathLog G ρ t :=
    sum_congr rfl fun t ht => hh t (mem_Ioc.mp ht).1.le
  unfold stopWeight cappedWeight
  rw [hh q le_rfl,he,hs]

private theorem cut_sum {m q : ℕ} (h : q ≤ m) (f : ℕ → ℝ) :
    ∑ t ∈ Ioc 0 m, f t = (∑ t ∈ Ioc q m, f t) + ∑ t ∈ Ioc 0 q, f t := by
  rw [←sum_union,show Ioc q m ∪ Ioc 0 q = Ioc 0 m by
    ext t; simp only [mem_union,mem_Ioc]; omega]
  exact disjoint_left.mpr fun _ ha hb => (mem_Ioc.mp ha).1.not_ge (mem_Ioc.mp hb).2

theorem stop_formula (hg : simple G) (π : Fin G.card ≃ ↥G) (hq : q ≤ G.card) (L : ℝ) :
    (if L < pathLog G π q ∧ capped G q L π then
      Real.exp (∑ t ∈ Ioc 0 G.card, pathLog G π t) else 0) =
    stopWeight G q L π * ∏ t ∈ Ioc 0 q,
      pairCount (residualSet π t).card / available G (residualSet π t) := by
  by_cases h : L < pathLog G π q
  · by_cases hc : capped G q L π
    · rw [ite_eq_left (And.intro h hc),stopWeight,ite_eq_left h,cappedWeight,ite_eq_left hc,
        cut_sum hq,Real.exp_add]
      congr 1
      rw [Real.exp_sum]
      refine prod_congr rfl (fun t ht => ?_)
      have ht' := Ioc_subset_Ioc le_rfl hq ht
      obtain ⟨he,ha,hb⟩ := path_fraction hg π ht'
      rw [pathLog,he,Real.exp_neg,Real.exp_log (div_pos ha hb),inv_div,
        residual_card π (mem_Ioc.mp ht').2]
    simp [stopWeight,cappedWeight,h,hc]
  simp [stopWeight,h]

theorem likelihood_nonnegative (hg : simple G) {S : Finset (V × V)} (hs : S ⊆ G) :
    0 ≤ likelihood G S := by
  apply nonneg_of_mul_nonneg_left _ (degreeWeight_pos (degree S))
  rw [terminal _ _ hg hs]
  exact mul_nonneg (by positivity) (finishBounds G S hg hs).1.le

private theorem fiber_sum (q : ℕ) (hq : q ≤ G.card) (L Z : ℝ)
    (h : ∀ I : Finset ↥G, I.card = q →
      (∑ π ∈ univ.filter (fun π : Fin G.card ≃ ↥G => (ranks G.card q).map π.toEmbedding = I),
        cappedWeight G q L π) ≤ q.factorial*Z)
    (A : Finset (Fin G.card ≃ ↥G)) (ρ : Fin G.card ≃ ↥G) :
    (∑ π ∈ A.filter (fun π => residualSet π q = residualSet ρ q),
      cappedWeight G q L π) ≤ q.factorial*Z := by
  let I := (ranks G.card q).map ρ.toEmbedding
  have hi : I.card = q := by unfold I; rw [card_map,ranks_card hq]
  refine le_trans ?_ (h I hi)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by
    unfold cappedWeight; split <;> positivity)
  intro π hπ
  have he := (mem_filter.mp hπ).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  ext e
  rw [←project_mem G _ e,←project_mem G I e,show project G I = residualSet ρ q by rfl,
    ←he]
  rfl

/-- Average the terminal steps over their internal orders and charge the resulting sum to the generating function. -/
theorem endContribution (G : Finset (V × V)) (d q : ℕ) (L a z Z : ℝ)
    (hg : simple G) (hr : regular G d) (hq : q ∈ Ioc 0 G.card)
    (ha : 0 < a) (haz : a ≤ z) (hZ : 0 ≤ Z)
    (h : ∀ I : Finset ↥G, I.card = q →
      (∑ π ∈ univ.filter (fun π : Fin G.card ≃ ↥G => (ranks G.card q).map π.toEmbedding = I),
        cappedWeight G q L π) ≤ q.factorial*Z) :
    (∑ π : Fin G.card ≃ ↥G, if L < pathLog G π q ∧ capped G q L π then
      Real.exp (∑ t ∈ Ioc 0 G.card, pathLog G π t) else 0) ≤
      Z * terminalCost (Fintype.card V) d q L a z := by
  let A := univ.filter (fun π : Fin G.card ≃ ↥G => L < pathLog G π q)
  let u (π : Fin G.card ≃ ↥G) := residualSet π q
  let T := A.image u
  have ht : ∀ S ∈ T, S ⊆ G ∧ S.card = q ∧ available G S ≤ (q : ℝ) * spill q L := by
    intro S hS
    obtain ⟨π,hπ,rfl⟩ := mem_image.mp hS
    exact ⟨residual_subset π _,residual_card π (mem_Ioc.mp hq).2,
      large_path hg π hq (mem_filter.mp hπ).2⟩
  have hb : ∑ S ∈ T, likelihood G S ≤ terminalCost (Fintype.card V) d q L a z :=
    terminalBound G T q d _ a z hg hr (mem_Ioc.mp hq).1 ha haz ht
  have hf : 0 < (q.factorial:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hf
  have hw := terminalAverage G G.card q (mem_Ioc.mp hq).2
    (fun S => pairCount S.card / available G S) (stopWeight G q L) (stop_exterior G q L)
  simp_rw [fun π => stop_formula hg π (mem_Ioc.mp hq).2 L]
  rw [hw]
  change (∑ π, stopWeight G q L π * likelihood G (u π)) ≤ _
  have he : (∑ π, stopWeight G q L π * likelihood G (u π)) =
      ∑ π ∈ A, cappedWeight G q L π * likelihood G (u π) := by
    simp only [A,sum_filter,stopWeight,ite_mul,zero_mul]
  rw [he,←sum_fiberwise_of_maps_to (t:=T) (g:=u) (fun π hπ => mem_image_of_mem u hπ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hZ) hf.le)
  rw [←mul_assoc,mul_sum]
  refine sum_le_sum fun S hS => ?_
  have hn := likelihood_nonnegative hg (ht S hS).1
  obtain ⟨ρ,_,rfl⟩ := mem_image.mp hS
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (fiber_sum q (mem_Ioc.mp hq).2 L Z h A ρ) hn)
  rw [sum_mul]
  refine sum_le_sum fun π hπ => ?_
  rw [show u π = u ρ from (mem_filter.mp hπ).2]

end EdgeOrders
