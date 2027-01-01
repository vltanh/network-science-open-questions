module

public import Entrance.Converse

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

namespace Avoidance

variable {n : ℕ}

abbrev Part (n : ℕ) := Finset (Fin n)

/-- No vertex outside A in S can be discovered from A. -/
def closed (f : Part n → Part n) (S A : Part n) := ∀ i ∈ S \ A, i ∉ f A

/-- Intersection of all closed subsets of S. -/
def least (f : Part n → Part n) (S : Part n) :=
  S.filter (fun i => ∀ A ⊆ S, closed f S A → i ∈ A)

variable {f : Part n → Part n} {S A : Part n}

theorem least_sub (f : Part n → Part n) (S : Part n) : least f S ⊆ S :=
  filter_subset _ _

theorem least_le (h : A ⊆ S) (hc : closed f S A) : least f S ⊆ A :=
  fun _ hi => (mem_filter.mp hi).2 A h hc

theorem closed_least (hf : Monotone f) (S : Part n) : closed f S (least f S) := by
  intro i hi h
  obtain ⟨his, hil⟩ := mem_sdiff.mp hi
  apply hil
  refine mem_filter.mpr ⟨his, ?_⟩
  intro A hA hclosed
  by_contra ha
  exact hclosed i (mem_sdiff.mpr ⟨his, ha⟩) (hf (least_le hA hclosed) h)

/-- Reachability in S stops at A exactly when the boundary is closed and
the exploration restricted to A reaches all of A. -/
theorem least_eq (hf : Monotone f) (h : A ⊆ S) :
    least f S = A ↔ closed f S A ∧ least f A = A := by
  constructor
  · intro he
    have hA : closed f S A := he ▸ closed_least hf S
    refine ⟨hA, Subset.antisymm (least_sub _ _) ?_⟩
    suffices hb : closed f S (least f A) by
      have hb' := least_le ((least_sub f A).trans h) hb
      exact he ▸ hb'
    intro i hi hi'
    obtain ⟨his, hil⟩ := mem_sdiff.mp hi
    by_cases hia : i ∈ A
    · exact closed_least hf A i (mem_sdiff.mpr ⟨hia, hil⟩) hi'
    · exact hA i (mem_sdiff.mpr ⟨his, hia⟩) (hf (least_sub _ _) hi')
  · rintro ⟨hc, he⟩
    have ht := least_le h hc
    refine Subset.antisymm ht ?_
    have hA : closed f A (least f S) := by
      intro i hi
      obtain ⟨hia, hil⟩ := mem_sdiff.mp hi
      exact closed_least hf S i (mem_sdiff.mpr ⟨h hia, hil⟩)
    have hh := least_le ht hA
    rwa [he] at hh

def grow (G : SimpleGraph (Fin n)) (M A : Part n) :=
  univ.filter fun i => i ∈ M ∨ ∃ j ∈ A, G.Adj i j

theorem grow_mono (G : SimpleGraph (Fin n)) (M : Part n) : Monotone (grow G M) := by
  intro A B h i hi
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rcases (mem_filter.mp hi).2 with hM | ⟨j, hj, hij⟩
  · exact Or.inl hM
  · exact Or.inr ⟨j, h hj, hij⟩

theorem grow_closed (G : SimpleGraph (Fin n)) (M S A : Part n) :
    closed (grow G M) S A ↔ (∀ i ∈ S \ A, i ∉ M) ∧ avoidsEdges G ((S \ A) ×ˢ A) := by
  constructor
  · intro h
    refine ⟨fun i hi hM => h i hi (mem_filter.mpr ⟨mem_univ _, Or.inl hM⟩), ?_⟩
    rintro ⟨i,j⟩ hij hG
    obtain ⟨hi, hj⟩ := mem_product.mp hij
    exact h i hi (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨j, hj, hG⟩⟩)
  · rintro ⟨hM, hG⟩ i hi hi'
    rcases (mem_filter.mp hi').2 with hm | ⟨j, hj, hij⟩
    · exact hM i hi hm
    · exact hG (i,j) (mem_product.mpr ⟨hi, hj⟩) hij

theorem graph_least (G : SimpleGraph (Fin n)) (M : Part n) :
    least (grow G M) univ = reached G M := by
  apply Subset.antisymm
  · refine least_le (subset_univ _) ?_
    intro i hi h
    have hn := (mem_sdiff.mp hi).2
    apply hn
    refine mem_filter.mpr ⟨mem_univ i, ?_⟩
    rcases (mem_filter.mp h).2 with hm | ⟨j, hj, hij⟩
    · exact ⟨i, hm, SimpleGraph.Reachable.refl _⟩
    · obtain ⟨k, hk, hkj⟩ := (mem_filter.mp hj).2
      exact ⟨k, hk, hkj.trans hij.symm.reachable⟩
  · intro i hi
    let A := least (grow G M) univ
    have hc : closed (grow G M) univ A := closed_least (grow_mono _ _) _
    have hg : grow G M A ⊆ A := by
      intro j hj
      by_contra h
      exact hc j (mem_sdiff.mpr ⟨mem_univ _, h⟩) hj
    have walk : ∀ {u v}, G.Walk u v → u ∈ A → v ∈ A := by
      intro u v w
      induction w with
      | nil => exact id
      | @cons u v w huv _ ih =>
        intro hu
        exact ih (hg (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨u, hu, huv.symm⟩⟩))
    obtain ⟨j, hj, ⟨p⟩⟩ := (mem_filter.mp hi).2
    exact walk p (hg (mem_filter.mpr ⟨mem_univ _, Or.inl hj⟩))

def service (x : Fin n → ℝ) (q s : ℝ) (A : Part n) := (s + ∑ i ∈ A, q*x i)/q

def discover (x : Fin n → ℝ) (q s : ℝ) (a : Fin n → ℝ) (A : Part n) :=
  marked a (service x q s A)

variable {x a : Fin n → ℝ} {q s : ℝ}

theorem service_nonneg (hx : ∀ i, 0 ≤ x i) (hq : 0 < q) (hs : 0 < s) (A : Part n) :
    0 ≤ service x q s A :=
  div_nonneg (add_nonneg hs.le (sum_nonneg fun i _ => mul_nonneg hq.le (hx i))) hq.le

theorem discover_mono (hx : ∀ i, 0 ≤ x i) (hq : 0 < q) (s : ℝ) (a : Fin n → ℝ) :
    Monotone (discover x q s a) := by
  intro A B hab i hi
  refine mem_filter.mpr ⟨mem_univ _, le_trans (mem_filter.mp hi).2 ?_⟩
  exact div_le_div_of_nonneg_right (add_le_add_right
    (sum_le_sum_of_subset_of_nonneg hab fun k _ _ => mul_nonneg hq.le (hx k)) _) hq.le

theorem discover_closed (x a : Fin n → ℝ) (q s : ℝ) (S A : Part n) :
    closed (discover x q s a) S A ↔ ∀ i ∈ S \ A, service x q s A < a i := by
  simp [closed, discover, marked]

theorem stop_least (hx : ∀ i, 0 ≤ x i) (hq : 0 < q) (hs : 0 < s)
    (htie : avoidsEnds x q s a) :
    least (discover x q s a) univ = marked a (stopTime x q s a) ∧
    stopTime x q s a - s/q = ∑ i ∈ marked a (stopTime x q s a), x i := by
  let T := stopTime x q s a
  let R := marked a T
  let A := least (discover x q s a) univ
  have hT := (queueCrossing n x q s a hx hq hs htie).1
  have hR : service x q s R ≤ T := by
    have he : (∑ i ∈ R, q*x i) - q*T ≤ -s := hT.1.2
    exact (div_le_iff₀ hq).mpr (by linarith)
  have hRA : A ⊆ R := by
    refine least_le (subset_univ _) ?_
    intro i hi hi'
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi').2.trans hR⟩)
  have hA : T ≤ service x q s A := by
    have hc : closed (discover x q s a) univ A := closed_least (discover_mono hx hq _ _) _
    have hd : discover x q s a A ⊆ A := by
      intro i hi
      by_contra hn
      exact hc i (mem_sdiff.mpr ⟨mem_univ _, hn⟩) hi
    have he : (∑ i ∈ discover x q s a A, q*x i) ≤ ∑ i ∈ A, q*x i :=
      sum_le_sum_of_subset_of_nonneg hd fun i _ _ => mul_nonneg hq.le (hx i)
    apply hT.2
    refine ⟨service_nonneg hx hq hs _, ?_⟩
    change (∑ i ∈ discover x q s a A, q*x i) - q * ((s + ∑ i ∈ A, q*x i)/q) ≤ -s
    rw [mul_div_cancel₀ _ hq.ne']
    linarith
  have hAR : R ⊆ A := by
    intro i hi
    by_contra hn
    exact closed_least (discover_mono hx hq s a) univ i
      (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
      (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans hA⟩)
  have he : A = R := Subset.antisymm hRA hAR
  refine ⟨he, ?_⟩
  rw [he] at hA
  have hT' : T = (s + ∑ i ∈ R, q*x i)/q := le_antisymm hA hR
  change T - s/q = ∑ i ∈ R, x i
  rw [hT', ← mul_sum]
  field_simp
  ring

end Avoidance

end Entrance
