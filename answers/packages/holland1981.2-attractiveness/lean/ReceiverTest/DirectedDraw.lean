module

public import ReceiverTest.ProductBlocks
public import ReceiverTest.PoissonGate

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Matching

abbrev Sites (n : ℕ) := Fin n × Fin n
abbrev Draws (n : ℕ) := Sites n → Cell
abbrev Pair (n : ℕ) := {p : Sites n // p.1 < p.2}

variable {n : ℕ} (x : Fin n → ℝ) (b : ℝ)

def baseRate (i j : Fin n) := arcProb (x i) (if i < j then x j else 0) b
def mutualRate (i : Fin n) := b*x i/(1+b*x i)
def laws (e : Sites n) := draw (x e.1) (baseRate x b e.1 e.2) (mutualRate x b e.1)
def experiment := Measure.pi (laws x b)

instance (e : Sites n) : IsProbabilityMeasure (laws x b e) := by unfold laws; infer_instance
instance : IsProbabilityMeasure (experiment x b) := by unfold experiment; infer_instance

def baseBit (i j : Fin n) (c : Cell) := direct (x i) (baseRate x b i j) c

def observation (w : Draws n) (i j : Fin n) : Bool :=
  if j < i ∧ baseBit x b j i (w (j,i)) = true then (w (i,j)).2.2
  else baseBit x b i j (w (i,j))

def counts (w : Draws n) (e : Sites n) := (w e).1
def joint := (experiment x b).map (fun w => (observation x b w,counts w))
def withCols := (experiment x b).map fun w => (observation x b w, fun j => ∑ i, counts w (i,j))

instance : IsProbabilityMeasure (joint x b) := map_probability _ _
instance : IsProbabilityMeasure (withCols x b) := map_probability _ _

lemma aggregate_joint (x : Odds) (b : ℕ → ℝ) (n : ℕ) :
    aggregate (fun n => joint (x n) (b n)) n = withCols (x n) (b n) := by
  unfold aggregate joint withCols
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

lemma base_prob (hx : ∀ i, 0 < x i ∧ 0 < b) (i j : Fin n) :
    0 ≤ baseRate x b i j ∧ baseRate x b i j ≤ 1 := by
  obtain ⟨hi,hb⟩ := hx i
  have hj : 0 ≤ if i < j then x j else 0 := by split; exact (hx j).1.le; exact le_rfl
  unfold baseRate arcProb
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

lemma rare_prob (hx : ∀ i, 0 < x i ∧ 0 < b) (i : Fin n) :
    0 ≤ mutualRate x b i ∧ mutualRate x b i ≤ 1 := by
  obtain ⟨hi,hb⟩ := hx i
  unfold mutualRate
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

lemma base_event (hx : ∀ i, 0 < x i ∧ 0 < b) (i j : Fin n) :
    (laws x b (i,j)).real {c | baseBit x b i j c = true} = baseRate x b i j ∧
    (laws x b (i,j)).real {c | baseBit x b i j c = true ∧ c.1 = 0} =
      max 0 (baseRate x b i j-chance (x i)) :=
  direct_law (x i) _ _ (hx i).1 (base_prob x b hx i j).1 (base_prob x b hx i j).2

lemma rare_event (hx : ∀ i, 0 < x i ∧ 0 < b) (i j : Fin n) :
    (laws x b (i,j)).real {c | c.2.2 = true} = mutualRate x b i :=
  draw_rare _ _ _ (rare_prob x b hx i).1 (rare_prob x b hx i).2

lemma directed_ne (i j : Fin n) (h : i ≠ j) : (i,j) ≠ (j,i) :=
  fun he => h (congrArg Prod.fst he)

lemma dyad_independent :
    iIndepFun (fun e : Pair n => fun w : Draws n =>
      (observation x b w e.val.1 e.val.2,observation x b w e.val.2 e.val.1)) (experiment x b) := by
  let D := fun e : Pair n => ({e.val,e.val.swap} : Finset (Sites n))
  have hd (i j : Pair n) (h : i ≠ j) : Disjoint (D i) (D j) := by
    rcases i with ⟨⟨a,b⟩,hi⟩
    rcases j with ⟨⟨c,d⟩,hj⟩
    simp only at hi hj
    rw [disjoint_left]
    rintro ⟨e,f⟩
    simp only [D,mem_insert,mem_singleton,Prod.mk.injEq,Prod.swap_prod_mk]
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    all_goals first | exact h rfl | exact (lt_asymm hi hj)
  refine product_blocks (laws x b) D hd _ ?_
  rintro ⟨⟨i,j⟩,h⟩ u v hu
  have a := hu (i,j) (by simp [D])
  have b' := hu (j,i) (by simp [D])
  simp only [observation,a,b']

end Matching

end ReceiverTest
