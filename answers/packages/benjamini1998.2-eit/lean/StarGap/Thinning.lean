module

public import StarGap.PathDefs
public import StarGap.Terminals

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

open Function

/-- Thin a crossing to a trace of pairs without adding an incidence. See `eq:abelian`. -/
theorem thinTrace {B V : Type} [Fintype B] (U X : B → Finset V) (A Z : V → Prop)
    (h : crosses A Z X) (hx : ∀ b, X b ⊆ U b) :
    ∃ P, trace U A Z P ∧ ∀ b, P b ⊆ X b := by
  suffices ∀ S : Finset B, ∃ P, crosses A Z P ∧
      (∀ b ∈ S, traversal (U b) (P b)) ∧ ∀ b, P b ⊆ X b by
    obtain ⟨P,hP,he,hx'⟩ := this univ
    exact ⟨P,⟨hP,fun b => he b (mem_univ b)⟩,hx'⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨X,h,by simp,fun _ => Subset.rfl⟩
  | @insert b S hb ih =>
    obtain ⟨P,hP,he,hx'⟩ := ih
    obtain ⟨T,hT,hc,ht⟩ : ∃ T : Finset V, T ⊆ P b ∧ reconnect A Z P b T ∧
        (T = ∅ ∨ #T = 2) := by
      by_cases h0 : reconnect A Z P b ∅
      · exact ⟨∅, empty_subset _,h0,Or.inl rfl⟩
      have ho : reconnect A Z P b (P b) := by simpa [reconnect] using hP
      obtain ⟨w,hw,z,hz,ha⟩ := anchors h0 ho
      exact ⟨{w,z},insert_subset hw (singleton_subset_iff.mpr hz),
        anchored_cross ha (by simp) (by simp), Or.inr (card_pair (anchored_ne ha))⟩
    refine ⟨update P b T,hc,?_,?_⟩
    · intro x hxS
      rcases mem_insert.mp hxS with rfl|hh
      · rw [update_self]
        exact ⟨(hT.trans (hx' _)).trans (hx _), ht⟩
      · rw [update_of_ne (show x ≠ b from fun h => hb (h ▸ hh))]
        exact he _ hh
    · intro x
      by_cases hxb : x = b
      · subst x
        rw [update_self]
        exact hT.trans (hx' _)
      · rw [update_of_ne hxb]
        exact hx' _

/-- A path of infinite range from the root crosses every finite interior. See `eq:abelian`. -/
theorem pathCrosses {G : Type} [AddCommGroup G] (N Λ : Finset G)
    (hsym : ∀ d ∈ N, -d ∈ N)
    (C : G → Prop) (hc : C 0) (hflip : ∀ u, ∀ d ∈ N, C (u+d) ↔ ¬ C u)
    (x : ℕ → G) (hx : escapes N x) :
    crosses (· ∈ N) (· ∈ (exits N Λ).image Prod.fst) (observed N Λ C x) := by
  intro W hW hA
  by_contra hno
  let R := N ∪ Λ.biUnion (neighbors N)
  let D (u : G) := (C u ∧ (u = 0 ∨ ∃ h : u ∈ Λ, ∀ v ∈ observed N Λ C x ⟨u,h⟩, W v)) ∨
      (¬ C u ∧ u ∈ R ∧ W u)
  have hD (n) : D (x n) := by
    induction n with
    | zero =>
      rw [hx.1]
      exact Or.inl ⟨hc, Or.inl rfl⟩
    | succ n ih =>
      let d := x (n+1) - x n
      have hd : d ∈ N := hx.2.1 n
      have he : x n + d = x (n+1) := by simp [d]
      have hf := hflip (x n) _ hd
      rw [he] at hf
      have hu : usesEdge x s(x n,x (n+1)) := ⟨n, rfl⟩
      rcases ih with ⟨hb,hmem⟩ | ⟨hw,hm,hw'⟩
      · refine Or.inr ⟨fun h => hf.mp h hb,?_⟩
        rcases hmem with ho|⟨hX,hY⟩
        · have hy : x (n+1) ∈ N := by simpa [d,ho] using hd
          exact ⟨mem_union_left _ hy,hA _ hy⟩
        · have hy : x (n+1) ∈ neighbors N (x n) := mem_image.mpr ⟨d,hd,he⟩
          exact ⟨mem_union_right _ (mem_biUnion.mpr ⟨_,hX,hy⟩),
            hY _ (mem_filter.mpr ⟨hy,hb,hu⟩)⟩
      · refine Or.inl ⟨hf.mpr hw,?_⟩
        by_cases ho : x (n+1) = 0
        · exact Or.inl ho
        have hneg := hsym d hd
        have hp : x (n+1) + -d = x n := by simp [d]
        by_cases hX : x (n+1) ∈ Λ
        · refine Or.inr ⟨hX,fun v hv => hW ⟨_,hX⟩ (x n) ?_ v hv hw'⟩
          exact mem_filter.mpr ⟨mem_image.mpr ⟨-d,hneg,hp⟩,hf.mpr hw,
            by rw [Sym2.eq_swap]; exact hu⟩
        · apply False.elim
          apply hno
          refine ⟨x n,mem_image.mpr ⟨(x n,-d), mem_filter.mpr
            ⟨mem_product.mpr ⟨hm,hneg⟩,?_⟩,rfl⟩,hw'⟩
          have hsub : x n - -d = x (n+1) := sub_eq_iff_eq_add.mpr hp.symm
          simpa only [hsub] using And.intro ho hX
  obtain ⟨n,hn⟩ := hx.2.2 (insert 0 (Λ ∪ R))
  apply hn
  rcases hD n with ⟨_, h|⟨h,_⟩⟩ | ⟨_,h,_⟩
  · exact mem_insert.mpr (Or.inl h)
  · exact mem_insert_of_mem (mem_union_left _ h)
  · exact mem_insert_of_mem (mem_union_right _ h)

/-- Distinct trace incidences give distinct unoriented edges by the bipartition. -/
theorem trace_shared {G Ω : Type} [AddCommGroup G] (N Λ : Finset G)
    (C : G → Prop) (hflip : ∀ u, ∀ d ∈ N, C (u+d) ↔ ¬ C u)
    (X : Ω → ℕ → G) (z : Ω × Ω) (P Q : Λ → Finset G)
    (hp : ∀ u, P u ⊆ observed N Λ C (X z.1) u)
    (hq : ∀ u, Q u ⊆ observed N Λ C (X z.2) u)
    (k : ℕ) (hk : k ≤ ∑ u, #(P u ∩ Q u)) : z ∈ shared X k := by
  let S := univ.sigma (fun u => P u ∩ Q u)
  let f : (Σ _ : Λ, G) → Sym2 G := fun p => s(p.1.val,p.2)
  have inj : Set.InjOn f S := by
    rintro ⟨u,v⟩ ha ⟨u',v'⟩ hb he
    have h1 := mem_filter.mp (hp u (mem_inter.mp (mem_sigma.mp ha).2).1)
    have h2 := mem_filter.mp (hp u' (mem_inter.mp (mem_sigma.mp hb).2).1)
    rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨_,hc⟩
    · have h := Subtype.ext (show u.val = u'.val from ha)
      subst u'
      exact congrArg (fun y => Sigma.mk u y) hb
    · obtain ⟨d,hd,he'⟩ := mem_image.mp h1.1
      have hx : C (u.val+d) := (he'.trans hc).symm ▸ h2.2.1
      exact ((hflip _ _ hd).mp hx h1.2.1).elim
  refine ⟨S.image f,?_,?_⟩
  · rw [card_image_of_injOn inj, card_sigma]
    exact hk
  · intro e he
    obtain ⟨⟨u,v⟩,hh,rfl⟩ := mem_image.mp he
    obtain ⟨h,h'⟩ := mem_inter.mp (mem_sigma.mp hh).2
    exact ⟨(mem_filter.mp (hp u h)).2.2,(mem_filter.mp (hq u h')).2.2⟩

end StarGap
