module

public import Broom.Rigidity

@[expose] public section
open Finset
noncomputable section

namespace Broom

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {o : V} {L : Finset V} {p : ℕ → V} {i : ℕ} {w : V → ℝ} {x q : ℝ}

/-- The vertices remaining after the leaves and the path up to but excluding p i. -/
def prefixRest (L : Finset V) (p : ℕ → V) (i : ℕ) :=
  univ \ (L ∪ (range i).image p)

/-- Total mass at the endpoint of a path prefix and beyond. -/
def prefixMass (w : V → ℝ) (L : Finset V) (p : ℕ → V) (i : ℕ) : ℝ :=
  ∑ v ∈ prefixRest L p i, w v

lemma mem_prefixRest {a : V} : a ∈ prefixRest L p i ↔ a ∉ L ∧ ∀ j, j < i → a ≠ p j := by
  simp [prefixRest, ne_comm]

namespace BroomPrefix

lemma rangeInj (F : BroomPrefix G o L p i) {j : ℕ} (hj : j ≤ i + 1) :
    Set.InjOn p (range j) :=
  F.inj.mono (fun _ h => show _ ≤ i from by have := mem_range.mp h; omega)

lemma disjoint (F : BroomPrefix G o L p i) {j : ℕ} (hj : j ≤ i + 1) :
    Disjoint L ((range j).image p) := by
  apply disjoint_right.mpr
  intro v hv
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
  exact F.off k (by have := mem_range.mp hk; omega)

lemma tailCard (F : BroomPrefix G o L p i) :
    #(prefixRest L p i) + 5 + i = Fintype.card V := by
  have a := card_sdiff_add_card_eq_card (subset_univ (L ∪ (range i).image p))
  rw [card_union_of_disjoint (F.disjoint (by omega)), F.leaves,
    card_image_of_injOn (F.rangeInj (by omega)), card_range, card_univ, ← Nat.add_assoc] at a
  exact a

lemma endpoint (F : BroomPrefix G o L p i) : p i ∈ prefixRest L p i := by
  refine mem_prefixRest.mpr ⟨F.off i le_rfl, ?_⟩
  intro j hj eq
  exact (ne_of_gt hj) (F.inj (show i ≤ i from le_rfl) hj.le eq)

lemma massFormula (F : BroomPrefix G o L p i) (w : V → ℝ) {j : ℕ} (hj : j ≤ i + 1) :
    prefixMass w L p j = (∑ v, w v) - ∑ v ∈ L, w v - ∑ k ∈ range j, w (p k) := by
  have a := sum_sdiff (f := w) (subset_univ (L ∪ (range j).image p))
  rw [sum_union (F.disjoint hj), sum_image (F.rangeInj hj)] at a
  rw [sub_sub]
  exact eq_sub_of_add_eq a

lemma adj (F : BroomPrefix G o L p i) {j : ℕ} (hj : j+1 ≤ i) :
    G.Adj (p j) (p (j+1)) := by
  rw [← G.mem_neighborFinset]
  cases j with
  | zero => rw [F.root, F.neighbors]; exact mem_insert_self _ _
  | succ j => rw [F.path j hj]; exact mem_insert_of_mem (mem_singleton_self _)

lemma front (F : BroomPrefix G o L p i) : G.Adj (p i) (p (i-1)) := by
  have h := F.len
  have s := (F.adj (show i-1+1 ≤ i by omega)).symm
  rwa [Nat.sub_add_cancel (show 1 ≤ i by omega)] at s

lemma leafWeight (F : BroomPrefix G o L p i) (E : Peak G o x w)
    (hx : 0 < x) {v : V} (hv : v ∈ L) : w v = 1/x := by
  have h := E.equation v
  rw [F.leaf v hv, sum_singleton, E.root] at h
  exact (eq_div_iff hx.ne').mpr (by linarith)

lemma leafMass (F : BroomPrefix G o L p i) (E : Peak G o x w)
    (hx : 0 < x) : ∑ v ∈ L, w v = 5/x := by
  rw [sum_congr rfl (fun _ hv => F.leafWeight E hx hv), sum_const, nsmul_eq_mul, F.leaves]
  norm_num
  ring

lemma firstWeight (F : BroomPrefix G o L p i) (E : Peak G o x w)
    (hx : 0 < x) : w (p 1) = x - 5/x := by
  have h := E.first
  rw [F.neighbors, sum_insert (F.off 1 (by have := F.len; omega)), F.leafMass E hx] at h
  linarith

lemma recurrence (F : BroomPrefix G o L p i) (E : Peak G o x w)
    {j : ℕ} (hj : j+2 ≤ i) : w (p j) + w (p (j+2)) = x * w (p (j+1)) := by
  have ne : p j ≠ p (j+2) := fun e =>
    (show j ≠ j+2 by omega) (F.inj (show j ≤ i by omega) hj e)
  have h := E.equation (p (j+1))
  rwa [F.path j hj, sum_pair ne] at h

lemma transfer (F : BroomPrefix G o L p i) (E : Peak G o x w)
    (hq : 0 < q) (hx : x = q + 1/q) {j : ℕ} (hj : j+1 ≤ i) :
    w (p 1) - q*w (p 0) = q^j * (w (p (j+1)) - q*w (p j)) ∧
    (x-2) * prefixMass w L p 1 + w (p 1) - w (p 0) =
      (x-2) * prefixMass w L p (j+1) + w (p (j+1)) - w (p j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨d,e⟩ := ih (by omega)
    have t := F.recurrence E hj
    have u : q*x = q^2+1 := by rw [hx]; field_simp
    have b : w (p (j+1)) - q*w (p j) = q * (w (p (j+2)) - q*w (p (j+1))) := by
      linarith only [congrArg (fun z => q*z) t, congrArg (fun z => z * w (p (j+1))) u]
    constructor
    · rw [d, b, pow_succ, mul_assoc]
    · rw [e, F.massFormula w (by omega), F.massFormula w (by omega), sum_range_succ _ (j+1)]
      linarith only [t]

/-- The eigenvector recurrence propagates the difference from geometric decay
and conserves the corresponding linear expression in the tail mass. -/
lemma conservation (F : BroomPrefix G o L p i) (E : Peak G o x w)
    (hq : 0 < q) (hu : q < 1) (hx : x = q + 1/q) :
    x - 5/x - q = q^(i-1) * (w (p i) - q*w (p (i-1))) ∧
    (x-2) * ((∑ v, w v) - (4 + (2*q-1)^2/(q*(1-q)))) =
      (x-2) * prefixMass w L p i + w (p i) - w (p (i-1)) - (x-1)*(x - 5/x - q) := by
  have hi := F.len
  have h := F.transfer E hq hx (show i-1+1 ≤ i by omega)
  have xp : 0 < x := by rw [hx]; positivity
  rw [Nat.sub_add_cancel (show 1 ≤ i by omega), F.root, E.root, mul_one,
    F.firstWeight E xp, F.massFormula w (by omega), F.leafMass E xp,
    sum_range_one, F.root, E.root] at h
  refine ⟨h.1, ?_⟩
  rw [← h.2, ← limitCost q hq hu, ← hx]
  have b : (x-2) * (q^2/(1-q)) = 1 - (x-1)*q := by
    have z := sub_pos.mpr hu
    rw [hx]
    field_simp
    ring
  linarith only [b]

lemma forkBounds (F : BroomPrefix G o L p i) (E : Peak G o x w)
    {a b : V} (hab : a ≠ b) (ha : a ∉ L) (hb : b ∉ L)
    (hfree : ∀ j, j ≤ i → a ≠ p j ∧ b ≠ p j)
    (hadjA : G.Adj (p i) a) (hadjB : G.Adj (p i) b) :
    w (p (i-1)) + w a + w b ≤ x*w (p i) ∧
    w (p i) + w a + w b ≤ prefixMass w L p i ∧
    (Fintype.card V = i+8 → w (p i) + w a + w b = prefixMass w L p i) := by
  have ne (j : ℕ) (hj : j ≤ i) : p j ∉ ({a,b} : Finset V) := by
    simp [(hfree j hj).1.symm, (hfree j hj).2.symm]
  have inside : ({p (i-1),a,b} : Finset V) ⊆ G.neighborFinset (p i) := by
    exact insert_subset ((G.mem_neighborFinset _ _).mpr F.front)
      (insert_subset ((G.mem_neighborFinset _ _).mpr hadjA)
        (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr hadjB)))
  have deep : ({p i,a,b} : Finset V) ⊆ prefixRest L p i := by
    exact insert_subset F.endpoint
      (insert_subset (mem_prefixRest.mpr ⟨ha, fun j hj => (hfree j hj.le).1⟩)
        (singleton_subset_iff.mpr (mem_prefixRest.mpr ⟨hb, fun j hj => (hfree j hj.le).2⟩)))
  have s := sum_le_sum_of_subset_of_nonneg inside (fun v _ _ => (E.pos v).le)
  rw [sum_insert (ne _ (by omega)), sum_pair hab, E.equation, ← add_assoc] at s
  have t := sum_le_sum_of_subset_of_nonneg deep (fun v _ _ => (E.pos v).le)
  rw [sum_insert (ne _ le_rfl), sum_pair hab, ← add_assoc] at t
  refine ⟨s,t,?_⟩
  intro eq
  have z := eq_of_subset_of_card_le deep (by
    rw [card_insert_of_notMem (ne _ le_rfl), card_pair hab]
    have := F.tailCard
    omega)
  rw [prefixMass, ← z, sum_insert (ne _ le_rfl), sum_pair hab, add_assoc]

end BroomPrefix
end Broom
