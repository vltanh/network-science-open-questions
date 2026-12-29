module

public import EdgeOrders.Deficit

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

variable {V : Type} [LinearOrder V] {G : Finset (V × V)} {d : ℕ}

theorem side_mem (u i : ↥G) (v : V) :
    i ∈ sideSites G u v ↔ i.val ∈ (incident G v).erase u.val := by simp [sideSites]

theorem line_mem (u i : ↥G) :
    i ∈ lineSites G u ↔ i.val ≠ u.val ∧
     (i.val.1 = u.val.1 ∨ i.val.2 = u.val.1 ∨ i.val.1 = u.val.2 ∨ i.val.2 = u.val.2) := by
  simp only [lineSites, mem_union, leftSites, rightSites, side_mem,
    mem_erase, incident, mem_filter, i.property]
  tauto

theorem line_disjoint (hg : simple G) (u : ↥G) :
    Disjoint (leftSites G u) (rightSites G u) :=
  disjoint_left.mpr fun _ hi hj =>
    triple_distinct hg u.property ((side_mem _ _ _).mp hi) ((side_mem _ _ _).mp hj) rfl

theorem side_sum {A : Type} [AddCommMonoid A] (u : ↥G) (v : V) (f : V × V → A) :
    (∑ i ∈ sideSites G u v, f i.val) = ∑ i ∈ (incident G v).erase u.val, f i := by
  refine sum_bij (fun i _ => i.val) (fun i => (side_mem u i v).mp)
    (fun _ _ _ _ => Subtype.ext) ?_ (fun _ _ => rfl)
  intro i hi
  have h := (mem_filter.mp (mem_erase.mp hi).2).1
  exact ⟨⟨i,h⟩,(side_mem _ _ _).mpr hi,rfl⟩

theorem side_card (hr : regular G d) (u : ↥G) {v : V} (hv : u.val.1 = v ∨ u.val.2 = v) :
    (sideSites G u v).card = d-1 := by
  have h : u.val ∈ incident G v := mem_filter.mpr ⟨u.property,hv⟩
  have hc : (incident G v).card = d := hr v
  simpa [card_erase_of_mem h,hc] using side_sum u v (fun _ => (1:ℕ))

private theorem endpoint_unique {x y : V} (h : x ≠ y)
    {i j : V × V} (hi : i.1 < i.2) (hj : j.1 < j.2)
    (hix : i.1 = x ∨ i.2 = x) (hiy : i.1 = y ∨ i.2 = y)
    (hjx : j.1 = x ∨ j.2 = x) (hjy : j.1 = y ∨ j.2 = y) :
    i = j := by apply Prod.ext <;> grind

theorem cross_unique (hg : simple G) {u i j k : ↥G} (hi : i ∈ leftSites G u)
    (hj : j ∈ rightSites G u) (hk : k ∈ rightSites G u)
    (hij : j ∈ lineSites G i) (hik : k ∈ lineSites G i) : j = k := by
  have hr (g : ↥G) (h : g ∈ rightSites G u) :
      (g.val.1 = u.val.2 ∨ g.val.2 = u.val.2) ∧
        ¬ (g.val.1 = u.val.1 ∨ g.val.2 = u.val.1) := by
    obtain ⟨hne,h₁⟩ := mem_erase.mp ((side_mem _ _ _).mp h)
    exact ⟨(mem_filter.mp h₁).2,fun h₂ => disjoint_left.mp (line_disjoint hg u)
      ((side_mem _ _ _).mpr (mem_erase.mpr ⟨hne,mem_filter.mpr ⟨g.property,h₂⟩⟩)) h⟩
  have hi' := (mem_filter.mp (mem_erase.mp ((side_mem _ _ _).mp hi)).2).2
  have hx : ¬ (i.val.1 = u.val.2 ∨ i.val.2 = u.val.2) := by
    intro h
    exact disjoint_left.mp (line_disjoint hg u) hi
      ((side_mem _ _ _).mpr (mem_erase.mpr
        ⟨(mem_erase.mp ((side_mem _ _ _).mp hi)).1,mem_filter.mpr ⟨i.property,h⟩⟩))
  obtain ⟨hj',hnj⟩ := hr _ hj
  obtain ⟨hk',hnk⟩ := hr _ hk
  rw [line_mem] at hij hik
  apply Subtype.ext
  rcases hi' with h | h
  · exact endpoint_unique (x:=u.val.2) (y:=i.val.2) (by grind)
      (hg _ j.property) (hg _ k.property) hj' (by grind) hk' (by grind)
  · exact endpoint_unique (x:=u.val.2) (y:=i.val.1) (by grind)
      (hg _ j.property) (hg _ k.property) hj' (by grind) hk' (by grind)

/-- The endpoint classes split the line graph into equal parts with a matching between them. -/
theorem lineModel (G : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d) :
    ((∀ u, (lineSites G u).card = 2*(d-1)) ∧ (∀ u, u ∉ lineSites G u) ∧
      (∀ u i, i ∈ lineSites G u ↔ u ∈ lineSites G i)) ∧
    ∀ u, (leftSites G u).card = d-1 ∧ (rightSites G u).card = d-1 ∧
      Disjoint (leftSites G u) (rightSites G u) ∧ lineSites G u = leftSites G u ∪ rightSites G u ∧
      ∀ i ∈ leftSites G u, (∑ j ∈ rightSites G u, if j ∈ lineSites G i then (1:ℝ) else 0) ≤ 1 := by
  have hl (u : ↥G) : (leftSites G u).card = d-1 := side_card hr _ (.inl rfl)
  have hr' (u : ↥G) : (rightSites G u).card = d-1 := side_card hr _ (.inr rfl)
  refine ⟨⟨fun u => ?_,fun u => ?_,fun u i => ?_⟩,fun u =>
    ⟨hl u,hr' u,line_disjoint hg u,rfl,fun i hi => ?_⟩⟩
  · rw [lineSites, card_union_of_disjoint (line_disjoint hg u), hl, hr', two_mul]
  · exact fun h => ((line_mem u u).mp h).1 rfl
  · rw [line_mem, line_mem]
    grind
  · rw [sum_boole, Nat.cast_le_one]
    refine card_le_one.mpr fun j hj k hk => ?_
    obtain ⟨hj,hij⟩ := mem_filter.mp hj
    obtain ⟨hk,hik⟩ := mem_filter.mp hk
    exact cross_unique hg hi hj hk hij hik

variable [Fintype V]

/-- The split line graph counts all forbidden pairs on every edge order. -/
theorem lineDeficit (G : Finset (V × V)) (t : ℕ) (hg : simple G) (π : Fin G.card ≃ ↥G) :
    let X (i : ↥G) := live π t i.val
    (∑ i, X i * ∑ j ∈ lineSites G i, X j) / 2 +
      (∑ u, (1-X u) * (∑ i ∈ leftSites G u, X i) * ∑ j ∈ rightSites G u, X j) =
    blocked G (residualSet π t) := by
  rw [liveExpansion]
  dsimp only
  congr 1
  · unfold rowPairs
    rw [incidence_sum hg (fun v i => ∑ j ∈ (incident G v).erase i, live π t i * live π t j)]
    rw [← sum_attach G, one_div, inv_mul_eq_div]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [lineSites, sum_union (line_disjoint hg i), leftSites, rightSites,
      side_sum _ _ (live π t), side_sum _ _ (live π t), mul_add, mul_sum, mul_sum]
  · rw [← sum_attach G]
    refine sum_congr rfl fun i _ => ?_
    rw [leftSites, rightSites, side_sum _ _ (live π t), side_sum _ _ (live π t), rowTriples]
    simp only [← sum_mul, ← mul_sum]
    ring

end EdgeOrders
