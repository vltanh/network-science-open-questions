module

public import ReceiverTest.ColumnExperiment

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace ColumnCenter

open Matching

variable {n : ℕ}

def supports {α : Type} (D : Finset (Sites n)) (f : Draws n → α) : Prop :=
  ∀ w w', (∀ p ∈ D, w p = w' p) → f w = f w'

lemma supports.indep {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {D E : Finset (Sites n)} {f : Draws n → α} {g : Draws n → β}
    (hf : supports D f) (hg : supports E g) (h : Disjoint D E)
    (x : Fin n → ℝ) (b : ℝ) : IndepFun f g (experiment x b) := by
  let fill := fun (S : Finset (Sites n)) (w : S → Cell) (p : Sites n) =>
    if h : p ∈ S then w ⟨p,h⟩ else default
  have hi : iIndepFun (fun p (w : Draws n) => w p) (experiment x b) :=
    iIndepFun_pi (μ := laws x b) (X := fun _ => id) (fun _ => aemeasurable_id)
  have h₁ : (f ∘ fill D) ∘ (fun (w : Draws n) (p : D) => w p) = f := by
    funext w
    exact hf _ _ (fun p hp => by simp [fill,hp])
  have h₂ : (g ∘ fill E) ∘ (fun (w : Draws n) (p : E) => w p) = g := by
    funext w
    exact hg _ _ (fun p hp => by simp [fill,hp])
  have h₃ := (hi.indepFun_finset D E h (fun i => measurable_pi_apply i)).comp
    (measurable_of_countable (f ∘ fill D)) (measurable_of_countable (g ∘ fill E))
  rw [h₁,h₂] at h₃
  exact h₃

def block (i j : Fin n) : Finset (Sites n) := {(i,j),(j,i)}

def footprint (j : Fin n) (t : Finset (Fin n)) := t.biUnion fun i => block i j

lemma block_eq {w w' : Draws n} {i j : Fin n}
    (h : ∀ p ∈ block i j, w p = w' p) (x : Fin n → ℝ) (b : ℝ) :
    signal x b i j w = signal x b i j w' ∧ counts w (i,j) = counts w' (i,j) := by
  have h₁ := h (i,j) (by simp [block])
  have h₂ := h (j,i) (by simp [block])
  simp [signal,arc,observation,counts,h₁,h₂]

lemma supports_signal (i j : Fin n) (x : Fin n → ℝ) (b : ℝ) :
    supports (block i j) (signal x b i j) := fun _ _ h => (block_eq h x b).1

lemma supports_summand (i j : Fin n) (x : Fin n → ℝ) (b : ℝ) (s : Finset (Fin n)) :
    supports (block i j) (summand x b j s i) := by
  intro w w' h
  obtain ⟨h₁,h₂⟩ := block_eq h x b
  simp [summand,input,poissonInput,h₁,h₂]

lemma supports_mixed (j : Fin n) (x : Fin n → ℝ) (b : ℝ) (s t : Finset (Fin n)) :
    supports (footprint j t) (mixed x b j s t) := by
  intro w w' h
  exact sum_congr rfl fun i hi =>
    supports_summand i j x b s w w' fun p hp => h p (mem_biUnion.mpr ⟨i,hi,hp⟩)

lemma blocks_disjoint (j i k : Fin n) (h : i ≠ k) : Disjoint (block i j) (block k j) := by
  rw [disjoint_left]
  rintro ⟨a,b⟩
  simp only [block,mem_insert,mem_singleton,Prod.mk.injEq]
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) (⟨h₁,h₂⟩|⟨h₁,h₂⟩) <;> exact h (by grind)

lemma separate (j i : Fin n) (t : Finset (Fin n)) (h : i ∉ t) :
    Disjoint (block i j) (footprint j t) := by
  rw [disjoint_left]
  intro p hp hp'
  obtain ⟨k,hk,hp''⟩ := mem_biUnion.mp hp'
  exact disjoint_left.mp (blocks_disjoint j i k (by rintro rfl;contradiction)) hp hp''

lemma separated_columns {j k : Fin n} (hjk : j ≠ k) {s t : Finset (Fin n)} (hk : k ∉ s) :
    Disjoint (footprint j s) (footprint k t) := by
  rw [disjoint_left]
  rintro ⟨a,b⟩ hp hp'
  obtain ⟨i,hi,h₁⟩ := mem_biUnion.mp hp
  obtain ⟨l,_,h₂⟩ := mem_biUnion.mp hp'
  simp only [block,mem_insert,mem_singleton,Prod.mk.injEq] at h₁ h₂
  grind

lemma Control.mixed_exp {x : Fin n → ℝ} {b C r : ℝ} (h : Control x b C r)
    (j : Fin n) (s t : Finset (Fin n)) :
    expControl (experiment x b) (mixed x b j s t) r (budget C) := by
  have hi : iIndepFun (summand x b j s) (experiment x b) :=
    product_blocks (laws x b) (fun i => block i j) (blocks_disjoint j) _
      (fun i => supports_summand i j x b s)
  have hs := sum_mgf_bound _ _ hi (fun i => measurable_of_countable _) (h.summand_control j s) t
  apply exp_control h.hr
  apply mgf_increase hs
  rw [← mul_sum,h.total]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ t) (fun i _ _ => (h.hx i).1.le))
    (zero_le_one.trans h.factor)

end ColumnCenter

end ReceiverTest
