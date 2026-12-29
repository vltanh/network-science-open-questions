module

public import EdgeOrders.Lines
public import EdgeOrders.Model
public import EdgeOrders.Fiber
public import EdgeOrders.GridDeficit

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

variable {V : Type} [LinearOrder V] {G : Finset (V × V)}

private theorem closed_symmetric {u v : V} (h : v ∈ closed G u) : u ∈ closed G v := by
  rcases mem_insert.mp h with rfl|h'
  · exact mem_insert_self _ _
  obtain ⟨e,he,hv⟩ := mem_image.mp h'
  obtain ⟨he,hu⟩ := mem_filter.mp he
  split at hv
  · rename_i h₁
    rw [←h₁,←hv]
    exact closed_right he
  · rename_i h₁
    rw [←hu.resolve_left h₁,←hv]
    exact closed_left he

private theorem site_symmetric {i j : ↥G} (hj : j ∈ siteH G i) : i ∈ siteH G j := by
  obtain ⟨v,hv,h₁⟩ := mem_biUnion.mp (mem_subtype.mp hj)
  have hj' := (mem_filter.mp h₁).2
  apply mem_subtype.mpr
  apply mem_biUnion.mpr
  have h (u : V) (hu : v ∈ closed G u) :
      u ∈ closed G j.val.1 ∪ closed G j.val.2 := by
    rcases hj' with h₁|h₁
    · exact mem_union_left _ (h₁.symm ▸ closed_symmetric hu)
    exact mem_union_right _ (h₁.symm ▸ closed_symmetric hu)
  rcases mem_union.mp hv with h₁|h₁
  · exact ⟨_,h _ h₁,mem_filter.mpr ⟨i.property,Or.inl rfl⟩⟩
  exact ⟨_,h _ h₁,mem_filter.mpr ⟨i.property,Or.inr rfl⟩⟩

theorem outer_site {g i j : ↥G} (hi : i ∈ leftSites G g) (hj : j ∈ rightSites G g) :
    j ∈ siteH G i := by
  have h₁ := (mem_filter.mp (mem_erase.mp ((side_mem _ _ _).mp hi)).2).2
  have h₂ := (mem_erase.mp ((side_mem _ _ _).mp hj)).2
  apply mem_subtype.mpr
  refine mem_biUnion.mpr ⟨g.val.2,?_,h₂⟩
  have he : g.val.2 ∈ closed G g.val.1 := closed_left g.property
  rcases h₁ with h|h
  · exact mem_union_left _ (h.symm ▸ he)
  exact mem_union_right _ (h.symm ▸ he)

/-- The contact relation is symmetric and each outer pair has at most four middle sites. -/
theorem siteMatrix (G : Finset (V × V)) :
    (∀ i j, j ∈ siteH G i ↔ i ∈ siteH G j) ∧
    ∀ i j, (univ.filter (fun g => i ∈ leftSites G g ∧ j ∈ rightSites G g)).card ≤
      if j ∈ siteH G i then 4 else 0 := by
  refine ⟨fun _ _ => ⟨site_symmetric,site_symmetric⟩,fun i j => ?_⟩
  let T := univ.filter (fun g : ↥G => i ∈ leftSites G g ∧ j ∈ rightSites G g)
  by_cases h : j ∈ siteH G i
  · rw [ite_eq_left h]
    let U (e : ↥G) := ({e.val.1,e.val.2} : Finset V)
    have hu (e : ↥G) : (U e).card ≤ 2 := (card_insert_le _ _).trans (by simp)
    have hs : project G T ⊆ U i ×ˢ U j := by
      intro g hg
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hg
      obtain ⟨h₁,h₂⟩ := (mem_filter.mp hx).2
      have ha := (mem_filter.mp (mem_erase.mp ((side_mem _ _ _).mp h₁)).2).2
      have hb := (mem_filter.mp (mem_erase.mp ((side_mem _ _ _).mp h₂)).2).2
      change x.val ∈ U i ×ˢ U j
      simp only [U,mem_product,mem_insert,mem_singleton]
      grind
    change T.card ≤ 4
    rw [←project_card G T]
    exact (card_le_card hs).trans (by rw [card_product]; exact Nat.mul_le_mul (hu i) (hu j))
  rw [ite_eq_right h]
  have h₀ : T = ∅ := by
    refine eq_empty_of_forall_notMem fun g hg => ?_
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hg).2
    exact h (outer_site h₁ h₂)
  exact (congrArg card h₀).le

/-- A uniform order induces the uniform law on live sets of each fixed size. -/
theorem subsetAverage {E : Type} [DecidableEq E] (G : Finset E) (t : ℕ) (ht : t ≤ G.card)
    (g : Finset ↥G → ℝ) :
    orderMean (fun π : Fin G.card ≃ ↥G => g ((ranks G.card t).map π.toEmbedding)) =
      (∑ S ∈ powersetCard t univ, g S) / (G.card.choose t : ℝ) := by
  let r := fun π : Fin G.card ≃ ↥G => (ranks G.card t).map π.toEmbedding
  have hr : ∀ π ∈ univ, r π ∈ powersetCard t univ :=
    fun π _ => mem_powersetCard.mpr ⟨subset_univ _,by unfold r; rw [card_map, ranks_card ht]⟩
  unfold orderMean
  change (∑ π, g (r π)) / _ = _
  rw [←sum_fiberwise_of_maps_to hr]
  have h (S) (hS : S ∈ powersetCard t (univ : Finset ↥G)) :
      (∑ π ∈ univ.filter (fun π => r π = S), g (r π)) =
        (t.factorial * (G.card-t).factorial : ℝ) * g S := by
    have hc := (mem_powersetCard.mp hS).2
    have hu : univ.filter (fun π => r π = S) = fiber G (project G S) := by
      ext π
      rw [mem_filter,mem_fiber,project_card,hc]
      simp [residualSet,project,r]
    rw [sum_congr rfl (fun π hπ => congrArg g (mem_filter.mp hπ).2),sum_const,nsmul_eq_mul,
      hu,fiberCard _ _ (project_subset G S),project_card,hc,Nat.cast_mul]
  rw [sum_congr rfl h,←mul_sum,←Nat.choose_mul_factorial_mul_factorial ht]
  have h₁ := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.choose_pos ht)
  have h₂ := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.factorial_pos t)
  have h₃ := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.factorial_pos (G.card-t))
  push_cast
  field_simp

/-- The independent polynomial for forbidden pairs differs from the exact mean by a summable term. -/
theorem independentDeficit (n d m t : ℕ) (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m)
    (ht : t ∈ Ioc 0 m) :
    let p := (t:ℝ)/m
    let ℓ := (d:ℝ)-1
    |(m*ℓ*p^2 + m*(1-p)*ℓ^2*p^2)/pairCount t - meanRatio m d t| ≤
      9*((d:ℝ)/(n-1:ℝ))/t := by
  dsimp
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (by have := (Grid.size_bounds hd hs he).1; omega)
  have ht' : (1:ℝ) ≤ t := Nat.one_le_cast.mpr (mem_Ioc.mp ht).1
  have ht₀ : (0:ℝ) < t := by linarith
  have h₁ : 0 < 2*(t:ℝ)-1 := by linarith
  have hz := Grid.ratio_approx hd hs he ht
  obtain ⟨hy,hy'⟩ := Grid.y_bounds (Nat.cast_pos.mp hm) ht
  obtain ⟨h₀,hv⟩ := Grid.v_bounds hd hs he hy hy'
  have h₂ : Grid.v m d (Grid.y m t) / (2*(t:ℝ)-1) ≤ Grid.rho n d / t :=
    div_le_div₀ (h₀.trans hv) hv ht₀ (by linarith)
  have h₃ : (m*((d:ℝ)-1)*((t:ℝ)/m)^2 + m*(1-(t:ℝ)/m)*((d:ℝ)-1)^2*((t:ℝ)/m)^2) /
      pairCount t = Grid.v m d (Grid.y m t) + Grid.v m d (Grid.y m t) / (2*(t:ℝ)-1) := by
    apply mul_right_cancel₀ h₁.ne'
    rw [add_mul, div_mul_cancel₀ _ h₁.ne',pairCount,← div_div,div_mul_cancel₀ _ h₁.ne']
    unfold Grid.v Grid.y
    field_simp
    ring
  rw [h₃]
  change _ ≤ 9*Grid.rho n d/t
  have h₄ := div_nonneg h₀ h₁.le
  rw [abs_le,mul_div_assoc] at hz ⊢
  constructor <;> linarith

end EdgeOrders
