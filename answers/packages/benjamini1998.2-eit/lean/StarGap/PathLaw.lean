module

public import StarGap.Thinning
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

open MeasureTheory

variable {G Ω I : Type} [AddCommGroup G] [MeasurableSpace Ω]

omit [AddCommGroup G] in
theorem edge_measurable (X : Ω → ℕ → G)
    (h : ∀ n y, MeasurableSet {ω | X ω n = y}) (u v : G) :
    MeasurableSet {ω | usesEdge (X ω) s(u,v)} := by
  unfold usesEdge
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun n => ?_
  simp only [Sym2.eq_iff]
  exact ((h n u).inter (h (n+1) v)).union ((h n v).inter (h (n+1) u))

theorem observed_measurable (N Λ : Finset G) (C : G → Prop)
    (X : Ω → ℕ → G) (h : ∀ n y, MeasurableSet {ω | X ω n = y})
    (P : Λ → Finset G) (hP : ∀ u, P u ⊆ region N Λ u) :
    MeasurableSet {ω | observed N Λ C (X ω) = P} := by
  have he : {ω | observed N Λ C (X ω) = P} =
      ⋂ u : Λ, ⋂ v ∈ region N Λ u, {ω | (C u.val ∧ usesEdge (X ω) s(u.val,v)) ↔ v ∈ P u} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h u v hv => ?_,fun hh => ?_⟩
    · rw [← h, observed, mem_filter, and_iff_right hv]
    · funext u
      ext v
      rw [observed, mem_filter]
      exact ⟨fun hh' => (hh u v hh'.1).mp hh'.2,
        fun hv => ⟨hP u hv,(hh u v (hP u hv)).mpr hv⟩⟩
  rw [he]
  refine MeasurableSet.iInter fun u => MeasurableSet.biInter
    (Finset.countable_toSet _) fun v _ => ?_
  exact MeasurableSet.iff ((MeasurableSet.const (C u.val)).inter (edge_measurable X h _ _))
    (MeasurableSet.const (v ∈ P u))

/-- Independent sampling from a finite partition transfers any upper tail bound
that holds on the corresponding unions of rectangles. -/
theorem partitionLaw [Fintype I] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : I → Set Ω) (hm : ∀ i, MeasurableSet (A i)) (hc : ∀ ω, ∃ i, ω ∈ A i)
    (hd : ∀ ω i j, ω ∈ A i → ω ∈ A j → i = j)
    (count : I → I → ℕ) (S : ℕ → Set (Ω × Ω))
    (hsub : ∀ i j k, k ≤ count i j → A i ×ˢ A j ⊆ S k)
    (θ K : ℝ) (h : ∀ k : ℕ, (μ.prod μ).real (S k) ≤ K * θ^k) :
    (∑ i, μ.real (A i)) = 1 ∧ tailControl (fun i => μ.real (A i)) count θ K := by
  constructor
  · have hd' : (↑(univ : Finset I) : Set I).PairwiseDisjoint A := by
      intro i _ j _ hn
      exact Set.disjoint_left.mpr fun ω h₁ h₂ => hn (hd ω i j h₁ h₂)
    have hu : (⋃ i ∈ (univ : Finset I), A i) = Set.univ :=
      Set.iUnion₂_eq_univ_iff.mpr fun ω => by
        obtain ⟨i,hi⟩ := hc ω
        exact ⟨i,mem_univ i,hi⟩
    rw [← measureReal_biUnion_finset hd' (fun i _ => hm i), hu, probReal_univ]
  · intro k
    let B : I × I → Set (Ω × Ω) := fun p => A p.1 ×ˢ A p.2
    let T := (univ : Finset (I × I)).filter (fun p => k ≤ count p.1 p.2)
    have hd' : (T : Set (I × I)).PairwiseDisjoint B := by
      intro i _ j _ hn
      apply Set.disjoint_left.mpr
      intro ω hi hj
      exact hn (Prod.ext (hd ω.1 _ _ hi.1 hj.1) (hd ω.2 _ _ hi.2 hj.2))
    calc
      _ = ∑ p ∈ T, (μ.prod μ).real (B p) := by
        unfold T B
        rw [sum_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        by_cases hle : k ≤ count i j <;> simp [hle, measureReal_prod_prod]
      _ = (μ.prod μ).real (⋃ p ∈ T, B p) :=
        (measureReal_biUnion_finset hd' (fun p _ => (hm p.1).prod (hm p.2))).symm
      _ ≤ (μ.prod μ).real (S k) := by
        refine measureReal_mono ?_
        exact Set.iUnion₂_subset fun p hp => hsub p.1 p.2 _ (mem_filter.mp hp).2
      _ ≤ K * θ^k := h k

/-- The finite trace distributions inherit the original tail estimate,
including its multiplicative constant. -/
theorem traceLaw (N Λ : Finset G)
    (hsym : ∀ d ∈ N, -d ∈ N)
    (C : G → Prop) (hc : C 0) (hflip : ∀ u, ∀ d ∈ N, C (u+d) ↔ ¬ C u)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℕ → G)
    (θ K : ℝ) (hlaw : pathLaw μ N X θ K) :
    ∃ (I : Type) (_ : Fintype I) (P : I → Λ → Finset G) (a : I → ℝ),
      (∀ i, regionTrace N Λ (P i)) ∧ (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
      tailControl a (contacts P (fun _ => (∅ : Finset Unit))) θ K := by
  let T := (states (region N Λ)).filter
    (crosses (· ∈ N) (· ∈ (exits N Λ).image Prod.fst))
  let A : T → Set Ω := fun i => {ω | observed N Λ C (X ω) = i.val}
  have hP (i : T) : ∃ P, regionTrace N Λ P ∧ ∀ b, P b ⊆ i.val b :=
    thinTrace _ _ _ _ (mem_filter.mp i.property).2
      (mem_states.mp (mem_filter.mp i.property).1)
  choose P htrace hle using hP
  have hm (i : T) : MeasurableSet (A i) :=
    observed_measurable N Λ C X hlaw.2.1 _ (mem_states.mp (mem_filter.mp i.property).1)
  have hex (ω : Ω) : ∃ i, ω ∈ A i := by
    have ht : observed N Λ C (X ω) ∈ T := mem_filter.mpr
      ⟨mem_states.mpr fun _ => filter_subset _ _,
        pathCrosses _ _ hsym C hc hflip _ (hlaw.1 ω)⟩
    exact ⟨⟨_,ht⟩,rfl⟩
  have hd (ω : Ω) (i j : T) (hi : ω ∈ A i) (hj : ω ∈ A j) : i = j :=
    Subtype.ext (Eq.trans (Eq.symm hi) hj)
  let count := contacts P (fun _ => (∅ : Finset Unit))
  have hs (i j : T) (k : ℕ) (hk : k ≤ count i j) : A i ×ˢ A j ⊆ shared X k := by
    intro z hz
    refine trace_shared N Λ C hflip X z (P i) (P j) ?_ ?_ k ?_
    · rw [show observed N Λ C (X z.1) = i.val from hz.1]
      exact hle i
    · rw [show observed N Λ C (X z.2) = j.val from hz.2]
      exact hle j
    · exact hk
  have hu := partitionLaw μ A hm hex hd count _ hs _ _ hlaw.2.2
  exact ⟨T,inferInstance,P,fun i => μ.real (A i), htrace,fun _ => measureReal_nonneg,hu⟩

theorem subcritical_region (N : Finset G) (r : ℝ) (hr : 0 < r) (hrp : r < pBond N)
    (hp : pBond N < 1) (ε : ℝ) (he : 0 < ε) :
    ∃ Λ : Finset G, 0 ∉ Λ ∧ regionProb N Λ r < ε := by
  by_contra hn
  have h (Λ : Finset G) (h0 : 0 ∉ Λ) : ε ≤ regionProb N Λ r :=
    le_of_not_gt fun h' => hn ⟨Λ,h0,h'⟩
  apply (not_le_of_gt hrp)
  refine csInf_le ⟨0,?_⟩ (Set.mem_insert_iff.mpr (Or.inr ⟨hr,hrp.trans hp,ε,he,h⟩))
  rintro b (hb | hb)
  · rw [hb]
    exact zero_le_one
  · exact hb.1.le

theorem path_compare (N : Finset G) (hsym : ∀ d ∈ N, -d ∈ N)
    (C : G → Prop) (hc : C 0) (hflip : ∀ u, ∀ d ∈ N, C (u+d) ↔ ¬ C u)
    (t : ℝ) (ht : t < 1)
    (hbound : ∀ θ K : ℝ, 0 < θ → θ < t → 0 < K →
      ∃ Λ : Finset G, 0 ∉ Λ ∧
        ∀ {I C : Type} [Fintype I] (P : I → Λ → Finset G) (extra : I → Finset C)
        (a : I → ℝ), (∀ i, regionTrace N Λ (P i)) → (∀ i, 0 ≤ a i) → ∑ i, a i = 1 →
        ¬ tailControl a (contacts P extra) θ K) :
    t ≤ pEIT N := by
  refine le_csInf ⟨1,Set.mem_insert _ _⟩ ?_
  intro θ hθ
  rcases Set.mem_insert_iff.mp hθ with rfl|⟨hθ,_,Ω,inst,μ,instμ,X,K,hK,hlaw⟩
  · exact ht.le
  · by_contra! hlt
    obtain ⟨Λ,_,hh⟩ := hbound _ _ hθ hlt hK
    obtain ⟨I,instI,P,a,hP,ha,hn,hc'⟩ := traceLaw N Λ hsym C hc hflip μ X θ K hlaw
    exact hh P _ a hP ha hn hc'

/-- The critical bond probability is strictly below every attainable intersection
rate, with a uniform gap. The coloring identifies the root component of the cover.
See `eq:abelian`. -/
theorem criticalGap {G : Type} [AddCommGroup G] (N : Finset G)
    (hN : 4 ≤ #N) (hsym : ∀ d ∈ N, -d ∈ N)
    (C : G → Prop) (hc : C 0) (hflip : ∀ u, ∀ d ∈ N, C (u+d) ↔ ¬ C u)
    (hp : 0 < pBond N) (hp' : pBond N < 1) :
    pBond N < pEIT N := by
  have hsub (r : ℝ) (hr : 0 < r) (hrp : r < pBond N) :=
    subcritical_region N r hr hrp hp'
  obtain ⟨t,hpt,ht,hbound⟩ := cayleyTailGap N hN hsym _ hp hp' hsub
  exact lt_of_lt_of_le hpt (path_compare N hsym C hc hflip t ht hbound)

theorem lattice_card (d : ℕ) : #(latticeSteps d) = d+d := by
  let e (i : Fin d) : Fin d → ℤ := Pi.single i 1
  let A := univ.image e
  have hi : Function.Injective e := by
    intro i j he
    by_contra hn
    have h := congrFun he i
    simp [e,hn] at h
  have hd : Disjoint A (A.image Neg.neg) := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy,he⟩ := mem_image.mp hx'
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have h := congrFun he i
    by_cases h' : i = j <;> simp [e,h'] at h
  have ha : #A = d := by simp [A, card_image_of_injective _ hi]
  exact (card_union_of_disjoint hd).trans (by rw [card_image_of_injective A neg_injective,ha])

theorem lattice_symm (d : ℕ) : ∀ u ∈ latticeSteps d, -u ∈ latticeSteps d := by
  intro u hu
  rcases mem_union.mp hu with hp|hn
  · exact mem_union_right _ (mem_image.mpr ⟨u,hp,rfl⟩)
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    rw [neg_neg]
    exact mem_union_left _ hv

theorem lattice_flip (d : ℕ) (u : Fin d → ℤ) (v) (hv : v ∈ latticeSteps d) :
    (∑ i, (u+v) i) % 2 = 0 ↔ ¬ (∑ i, u i) % 2 = 0 := by
  have h : (∑ i, v i) = 1 ∨ (∑ i, v i) = -1 := by
    rcases mem_union.mp hv with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      left
      simp [Pi.single_apply]
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      right
      simp [Pi.single_apply]
  simp only [Pi.add_apply,sum_add_distrib]
  omega

/-- Strict separation on the nearest-neighbor integer lattice, given
nontriviality of its bond threshold. See `thm:lattice`. -/
theorem latticeGap (d : ℕ) (hd : 2 ≤ d)
    (hp : 0 < pBond (latticeSteps d)) (hp' : pBond (latticeSteps d) < 1) :
    pBond (latticeSteps d) < pEIT (latticeSteps d) := by
  exact criticalGap _ (by rw [lattice_card]; omega) (lattice_symm d)
    (fun x => (∑ i, x i) % 2 = 0) (by simp) (lattice_flip d) hp hp'

end StarGap
