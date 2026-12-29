module

public import StarGap.SixLocal

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

open Function

variable {V B : Type} {U : B → Finset V} {A Z : V → Prop} {X : B → Finset V}
    {x : B} {w z y : V}

def pairEvent (A Z : V → Prop) (x : B) (e : Finset V) (X : B → Finset V) : Prop :=
  ¬ reconnect A Z X x ∅ ∧ reconnect A Z X x e

def markEvent (U : B → Finset V) (A Z : V → Prop) (x : B)
    (e F : Finset V) (X : B → Finset V) : Prop :=
  pairEvent A Z x e X ∧ 2 ≤ multiplicity (U x) (reconnect A Z X x) F

theorem pair_split (h : pairEvent A Z x {w,z} X) :
    anchored A Z X x w z ∨ anchored A Z X x z w := by
  obtain ⟨u,hu,v,hv,ha⟩ := anchors h.1 h.2
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact (anchored_ne ha rfl).elim
  · exact Or.inl ha
  · exact Or.inr ha
  · exact (anchored_ne ha rfl).elim

theorem pair_mark (hw : w ∈ U x) (hz : z ∈ U x) (hy : y ∈ U x)
    (hyw : y ≠ w) (hyz : y ≠ z)
    (h : pairEvent A Z x {w,z} X)
    (hc : reach A (update X x ∅) y ∨ reach Z (update X x ∅) y) :
    markEvent U A Z x {w,z} {y,w,z} X := by
  refine ⟨h,?_⟩
  rcases pair_split h with ha|ha
  · exact color_multiple hw hz hy hyw hyz ha hc
  · rw [show ({y,w,z} : Finset V) = {y,z,w} by rw [pair_comm w z]]
    exact color_multiple hz hw hy hyz hyw ha hc

theorem paint_pair (hw : w ∈ U x) (hz : z ∈ U x) (hy : y ∈ U x)
    (hyw : y ≠ w) (hyz : y ≠ z)
    {u : B} (hu : u ≠ x) (huw : w ∈ U u) (huy : y ∈ U u)
    (hX : X u ⊆ U u) (h : pairEvent A Z x {w,z} X) :
    ∃ S ∈ (U u).powerset, markEvent U A Z x {w,z} {y,w,z} (update X u S) ∧
      X u ⊆ S ∧ S ⊆ X u ∪ {w,y} := by
  rcases pair_split h with ha|ha
  · obtain ⟨S,hS,hb,hc,h1,h2⟩ := paint_anchored hu huw huy hX ha
    have he : pairEvent A Z x {w,z} (update X u S) :=
      ⟨hb.1,anchored_cross hb (by simp) (by simp)⟩
    exact ⟨S,hS,pair_mark hw hz hy hyw hyz he hc,h1,h2⟩
  · have ha' : anchored Z A X x w z := ⟨mt crosses_comm.mpr ha.1,ha.2.2,ha.2.1⟩
    obtain ⟨S,hS,hb,hc,h1,h2⟩ := paint_anchored hu huw huy hX ha'
    have hb' : anchored A Z (update X u S) x z w :=
      ⟨mt crosses_comm.mpr hb.1,hb.2.2,hb.2.1⟩
    have he : pairEvent A Z x {w,z} (update X u S) :=
      ⟨hb'.1,anchored_cross hb' (by simp) (by simp)⟩
    exact ⟨S,hS,pair_mark hw hz hy hyw hyz he hc.symm,h1,h2⟩

variable {W : B → Finset V → ℝ} {r c : ℝ}

/-- Independent star laws with uniformly controlled density ratios. -/
structure Comparable (U : B → Finset V) (W : B → Finset V → ℝ) (r c : ℝ) : Prop where
  pos : 0 < r
  lt : r < 1
  ratio : 0 < c
  ratio' : c ≤ 1
  normal : ∀ x, ∑ S ∈ (U x).powerset, W x S = 1
  bounds : ∀ x, ∃ t L, r ≤ t ∧ t < 1 ∧ 0 < L ∧
    ∀ S ∈ (U x).powerset, c * L * atom (U x) t S ≤ W x S ∧ W x S ≤ L * atom (U x) t S

theorem Comparable.nonneg (h : Comparable U W r c) :
    ∀ u, ∀ T ∈ (U u).powerset, 0 ≤ W u T := by
  intro u T ht
  obtain ⟨t,L,hrt,ht',hl,hw⟩ := h.bounds u
  exact (mul_nonneg (mul_nonneg h.ratio.le hl.le)
    (atom_nonneg _ _ (h.pos.le.trans hrt) ht'.le)).trans (hw T ht).1

theorem eligible_iff : y ∈ eligible U A Z x w z ↔ y ∈ U x ∧ y ≠ w ∧ y ≠ z ∧
    (A y ∨ Z y ∨ ∃ u, u ≠ x ∧ w ∈ U u ∧ y ∈ U u) := mem_filter

variable [Fintype B]

theorem Comparable.repair (h : Comparable U W r c)
    (u : B) (H : Finset V) (hH : #H ≤ 2)
    (E F : (B → Finset V) → Prop)
    (he : ∀ X, X u ⊆ U u → E X →
      ∃ T ∈ (U u).powerset, F (update X u T) ∧ X u ⊆ T ∧ T ⊆ X u ∪ H) :
    c*r^2 * expectation U W (fun X => hit (E X)) ≤ expectation U W (fun X => hit (F X)) := by
  obtain ⟨t,L,hrt,ht,hl,hw⟩ := h.bounds u
  rw [resample (w := W) u (h.normal u) (fun _ _ => rfl) (fun X => hit (E X)),
      resample (w := W) u (h.normal u) (fun _ _ => rfl) (fun X => hit (F X))]
  unfold expectation
  rw [mul_sum]
  refine sum_le_sum fun X hX => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (likelihood_nonneg h.nonneg _ hX)
  have hh : ∀ S ∈ (U u).powerset, E (update X u S) →
      ∃ T ∈ (U u).powerset, F (update X u T) ∧ S ⊆ T ∧ T ⊆ S ∪ H := by
    intro S hs he'
    simpa only [update_self,update_idem] using
      he (update X u S) (by simpa using mem_powerset.mp hs) he'
  have hm := localRepair _ H hH _ t c L (h.pos.trans_le hrt) ht h.ratio hl hw
    (fun S => E (update X u S)) (fun T => F (update X u T)) hh
  refine le_trans ?_ hm
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.pos.le hrt 2) h.ratio.le) ?_
  exact sum_nonneg fun S hs => mul_nonneg (h.nonneg _ S hs) (hit_nonneg _)

theorem Comparable.repair_pair (h : Comparable U W r c)
    (hw : w ∈ U x) (hz : z ∈ U x) (hy : y ∈ eligible U A Z x w z) :
    c*r^2 * expectation U W (fun X => hit (pairEvent A Z x {w,z} X)) ≤
      expectation U W (fun X => hit (markEvent U A Z x {w,z} {y,w,z} X)) := by
  obtain ⟨hy,hyw,hyz,hq⟩ := eligible_iff.mp hy
  rcases hq with hA|hZ|⟨u,hu,huw,huy⟩
  · refine h.repair x ∅ (by simp) _ _ fun X hX he => ?_
    refine ⟨X x,mem_powerset.mpr hX,?_,Subset.rfl,subset_union_left⟩
    rw [update_eq_self]
    exact pair_mark hw hz hy hyw hyz he (Or.inl (reach_base hA))
  · refine h.repair x ∅ (by simp) _ _ fun X hX he => ?_
    refine ⟨X x,mem_powerset.mpr hX,?_,Subset.rfl,subset_union_left⟩
    rw [update_eq_self]
    exact pair_mark hw hz hy hyw hyz he (Or.inr (reach_base hZ))
  · exact h.repair u {w,y} (by rw [card_pair hyw.symm]) _ _
      fun X => paint_pair hw hz hy hyw hyz hu huw huy

theorem Comparable.repair_fan (h : Comparable U W r c) (hs : severalSquares U A Z)
    (e : Finset V) (he : e ∈ (U x).powersetCard 2) :
    3*c*r^2 * expectation U W (fun X => hit (pairEvent A Z x e X)) ≤
      ∑ F ∈ fan (U x) e, expectation U W (fun X => hit (markEvent U A Z x e F X)) := by
  obtain ⟨he,he'⟩ := mem_powersetCard.mp he
  obtain ⟨w,z,hne,rfl⟩ := card_eq_two.mp he'
  have hw := he (show w ∈ ({w,z} : Finset V) from by simp)
  have hz := he (show z ∈ ({w,z} : Finset V) from by simp)
  let K := eligible U A Z x w z
  have hk : (3:ℝ) ≤ #K := by exact_mod_cast hs x w hw z hz hne
  let φ := fun y => ({y,w,z} : Finset V)
  have ho (y) (hy : y ∈ K) : y ∉ ({w,z} : Finset V) := by
    obtain ⟨_,hn,hn',_⟩ := eligible_iff.mp hy
    simp [hn,hn']
  have hi : Set.InjOn φ ↑K := fun y hy _ _ h => (insert_inj (ho y hy)).mp h
  have hf : K.image φ ⊆ fan (U x) {w,z} := by
    intro F hF
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hF
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset (eligible_iff.mp hy).1 he,
      by unfold φ; rw [card_insert_of_notMem (ho y hy),he']⟩,subset_insert _ _⟩
  let E := expectation U W (fun X => hit (pairEvent A Z x {w,z} X))
  have h0 (P : (B → Finset V) → Prop) :
      0 ≤ expectation U W (fun X => hit (P X)) :=
    sum_nonneg fun X hX => mul_nonneg (likelihood_nonneg h.nonneg X hX) (hit_nonneg _)
  calc
    _ ≤ ∑ _ ∈ K, c*r^2*E := by
      rw [sum_const,nsmul_eq_mul]
      have hn : 0 ≤ E := h0 _
      have hc := h.ratio
      linarith only [mul_le_mul_of_nonneg_right hk (show 0 ≤ c*r^2*E from by positivity)]
    _ ≤ ∑ F ∈ K.image φ,
        expectation U W (fun X => hit (markEvent U A Z x {w,z} F X)) := by
      rw [sum_image hi]
      exact sum_le_sum fun y hy => h.repair_pair hw hz hy
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hf fun _ _ _ => h0 _

omit [Fintype B] in
theorem pair_indicator (U : B → Finset V) (A Z : V → Prop) (x : B) (X : B → Finset V) :
    pairCount (U x) (reconnect A Z X x) =
      ∑ e ∈ (U x).powersetCard 2, hit (pairEvent A Z x e X) := by
  by_cases hn : reconnect A Z X x ∅
  · simp [pairCount,pairEvent,hn]
  rw [pairCount,ite_eq_right hn]
  have he : (#(goodPairs (U x) (reconnect A Z X x)) : ℝ) =
      ∑ _ ∈ goodPairs (U x) (reconnect A Z X x), (1:ℝ) := by simp
  rw [he,goodPairs,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases hc : reconnect A Z X x e <;> simp [pairEvent,hn,hc]

omit [Fintype B] in
theorem mark_indicator (U : B → Finset V) (A Z : V → Prop) (x : B) (X : B → Finset V) :
    markedCount (U x) (reconnect A Z X x) =
      ∑ e ∈ (U x).powersetCard 2, ∑ F ∈ fan (U x) e, hit (markEvent U A Z x e F X) := by
  by_cases hn : reconnect A Z X x ∅
  · simp [markedCount,pairEvent,markEvent,hn]
  rw [markedCount,ite_eq_right hn,goodPairs,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases hc : reconnect A Z X x e <;> simp [pairEvent,markEvent,hn,hc]

theorem expectation_sum {J : Type} (U : B → Finset V) (W : B → Finset V → ℝ)
    (T : Finset J) (f : J → (B → Finset V) → ℝ) :
    expectation U W (fun X => ∑ j ∈ T, f j X) =
      ∑ j ∈ T, expectation U W (f j) := by
  simp only [expectation,mul_sum]
  rw [sum_comm]

/-- The repair estimate averaged over all eligible third ports. See `eq:ordered`. -/
theorem Comparable.marked (h : Comparable U W r c) (hs : severalSquares U A Z) (x : B) :
    3*c*r^2 * expectation U W (fun X => pairCount (U x) (reconnect A Z X x)) ≤
      expectation U W (fun X => markedCount (U x) (reconnect A Z X x)) := by
  simp only [pair_indicator,mark_indicator,expectation_sum]
  rw [mul_sum]
  exact sum_le_sum (fun e he => h.repair_fan hs e he)

end StarGap
