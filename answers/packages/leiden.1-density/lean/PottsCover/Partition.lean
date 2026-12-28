module

public import PottsCover.Bound

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PottsCover

variable {V : Type}

variable {G : SimpleGraph V} {g : ℝ} {P : Finset (Finset V)} {C D : Finset V} {u v : V}

lemma sum_parts [Fintype V] (hp : IsPartition P) (f : V → ℝ) :
    (∑ v, f v) = ∑ C ∈ P, ∑ v ∈ C, f v := by
  have h : (↑P : Set (Finset V)).PairwiseDisjoint id := by
    intro C hc D hd hn
    refine disjoint_left.mpr fun v hvc hvd => hn ?_
    exact (hp.1 v).unique ⟨hc, hvc⟩ ⟨hd, hvd⟩
  have hU : univ = P.biUnion id := by
    ext v
    obtain ⟨C, ⟨hc,hv⟩, _⟩ := hp.1 v
    exact iff_of_true (mem_univ v) (mem_biUnion.mpr ⟨C, hc, hv⟩)
  rw [hU, sum_biUnion h]
  rfl

lemma small_part (hv : v ∈ D) (hs : ¬2 ≤ D.card) : D = {v} := by
  have hD := card_pos.mpr (show D.Nonempty from ⟨v, hv⟩)
  obtain ⟨x, rfl⟩ := card_eq_one.mp (show D.card = 1 by omega)
  rw [mem_singleton.mp hv]

lemma price_range (G : SimpleGraph V) (g : ℝ) (C : Finset V) (u : V) :
    0 ≤ price G g C u ∧ price G g C u ≤ 1 := by
  unfold price
  split
  · split <;> norm_num
  · norm_num

lemma price_half (G : SimpleGraph V) (g : ℝ) (u : V) (hc : 2 ≤ C.card) :
    1/2 ≤ price G g C u := by
  rw [price, ite_eq_left hc]
  split <;> norm_num

lemma single_neighbor (hlt : g < 1) (hn : NodeOptimal G g P)
    (hc : C ∈ P) (hu : u ∈ C) (hd : {v} ∈ P) (e : G.Adj u v) :
    price G g C u = 1 := by
  have hn' : {v} ≠ C := by
    intro he
    rw [← he] at hu
    exact e.ne (mem_singleton.mp hu)
  have h := hn C hc {v} (mem_insert_of_mem hd) hn' u hu
  have ht : 1-g ≤ slack G g C u := by
    simpa only [offer, arcs, deg, sum_singleton, edge, ite_eq_left e,
      card_singleton, Nat.cast_one, mul_one] using h
  have hs : 2 ≤ C.card := by
    by_contra hh
    rw [small_part hu hh] at ht
    simp [slack, deg] at ht
    linarith
  have hl : u ∉ low G g C := fun hu' => (not_lt.mpr ht) (mem_filter.mp hu').2
  simp [price, hs, hl]

lemma prices_cover (hlt : g < 1) (hn : NodeOptimal G g P)
    (hc : C ∈ P) (hu : u ∈ C) (hd : D ∈ P) (hv : v ∈ D) (e : G.Adj u v) :
    1 ≤ price G g C u + price G g D v := by
  by_cases hs : 2 ≤ C.card
  · by_cases ht : 2 ≤ D.card
    · linarith [price_half G g u hs, price_half G g v ht]
    · have hD : {v} ∈ P := (small_part hv ht) ▸ hd
      rw [single_neighbor hlt hn hc hu hD e]
      linarith [(price_range G g D v).1]
  · have hC : {u} ∈ P := (small_part hu hs) ▸ hc
    rw [single_neighbor hlt hn hd hv hC e.symm]
    linarith [(price_range G g C u).1]

lemma priced [Fintype V] (G : SimpleGraph V) (g : ℝ) (P : Finset (Finset V))
    (hg : 0 < g) (hlt : g < 1) (hp : IsPartition P)
    (hd : ∀ C ∈ P, Dense G g C) (hn : NodeOptimal G g P) :
    ∃ x : V → ℝ, (∀ C ∈ P, ∀ v ∈ C, x v = price G g C v) ∧ Covers G x ∧
      (1-g) * (∑ v, x v) ≤ 2 * quality G g P := by
  choose B hB using fun v => (hp.1 v).exists
  let x := fun v => price G g (B v) v
  refine ⟨x, ?_, ⟨fun v => price_range G g (B v) v, ?_⟩, ?_⟩
  · intro C hc v hv
    unfold x
    rw [(hp.1 v).unique (hB v) ⟨hc,hv⟩]
  · exact fun u v e => prices_cover hlt hn (hB u).1 (hB u).2 (hB v).1 (hB v).2 e
  · rw [sum_parts hp, quality, mul_sum, mul_sum]
    refine sum_le_sum fun C hc => ?_
    have hx : (∑ v ∈ C, x v) = ∑ v ∈ C, price G g C v := by
      refine sum_congr rfl fun v hv => ?_
      unfold x
      rw [(hp.1 v).unique (hB v) ⟨hc,hv⟩]
    rw [hx]
    exact blockCost G g C hg hlt (hd C hc)

/-- The block prices furnish a feasible fractional cover at bounded cost. See `thm:cover`. -/
theorem vertexCover {V : Type} [Fintype V] (G : SimpleGraph V) (g : ℝ)
    (P : Finset (Finset V)) (hg : 0 < g) (hlt : g < 1)
    (hp : IsPartition P) (hd : ∀ C ∈ P, Dense G g C) (hn : NodeOptimal G g P) :
    CostBound G g P := by
  obtain ⟨x, _, hx⟩ := priced G g P hg hlt hp hd hn
  exact ⟨x, hx⟩

/-- The same cover bound holds at every subset optimum. See `cor:subset`. -/
theorem subsetCover {V : Type} [Fintype V] (G : SimpleGraph V) (g : ℝ)
    (P : Finset (Finset V)) (hg : 0 < g) (hlt : g < 1)
    (hp : IsPartition P) (hs : SubsetOptimal G g P) :
    CostBound G g P := by
  apply vertexCover G g P hg hlt hp
  · intro C hc S hsC
    have h := hs C hc ∅ (mem_insert_self _ _) (hp.2 C hc).ne_empty.symm S hsC
    simpa [offer, arcs, deg] using h
  · intro C hc D hd hn v hv
    rw [← offer_one G g hv]
    exact hs C hc D hd hn {v} (singleton_subset_iff.mpr hv)

end PottsCover
