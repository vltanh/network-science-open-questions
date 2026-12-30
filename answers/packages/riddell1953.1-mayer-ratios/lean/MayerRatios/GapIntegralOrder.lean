module

public import MayerRatios.GapBounds
public import MayerRatios.TestBlock

@[expose] public section

namespace MayerRatios.Jacobi.Gap

open Finset MeasureTheory Test
open scoped Classical
noncomputable section

variable {b L : ℝ} {a : Bool} {ι : Type}

/-- With a fixed particle at the left boundary, enforce its interaction. -/
def gate (b : ℝ) (a : Bool) (y : ℝ) : Prop :=
  a = true → shell b (fun _ => y) = 0

def fits (b : ℝ) (a : Bool) (L : ℝ) (x : ι → Space 1) : Prop :=
  (∀ i, x i 0 ∈ Set.Icc (0:ℝ) L) ∧
  (∀ i j, i ≠ j → shell b (x i - x j) = 0) ∧
  (a = true → ∀ i, shell b (x i) = 0)

def first (i : ι) (x : ι → Space 1) : Prop := ∀ j, x i 0 ≤ x j 0

def base (b : ℝ) (a : Bool) (L : ℝ) (x : ι → Space 1) : ℝ :=
  if fits b a L x then 1 else 0

def least (b : ℝ) (a : Bool) (L : ℝ) (i : ι) (x : ι → Space 1) : ℝ :=
  if first i x then base b a L x else 0

def step (b : ℝ) (a : Bool) (L y : ℝ) : ℝ :=
  if y ∈ Set.Icc (0:ℝ) L ∧ gate b a y then 1 else 0

lemma as_constant (x : Space 1) : (fun _ : Fin 1 => x 0) = x := by
  funext i
  fin_cases i
  rfl

lemma in_box (x : Space 1) : x ∈ sectionBox L ↔ x 0 ∈ Set.Icc (0:ℝ) L := by
  constructor
  · exact fun h => ⟨h.1 0,h.2 0⟩
  intro h
  exact ⟨fun i => by fin_cases i; exact h.1,fun i => by fin_cases i; exact h.2⟩

lemma hard_gap {x : Space 1} (hx : 0 ≤ x 0) (h : shell b x = 0) : 3 ≤ x 0 := by
  by_contra! hn
  simp [shell,abs_of_nonneg hx,hn] at h

lemma extended {x y : Space 1} (hx : 0 ≤ x 0) (hy : 0 ≤ y 0)
    (h₁ : shell b x = 0) (h₂ : shell b y = 0) : shell b (x+y) = 0 := by
  have h : 6 ≤ |(x+y) 0| := by
    rw [Pi.add_apply,abs_of_nonneg (add_nonneg hx hy)]
    linarith only [hard_gap hx h₁,hard_gap hy h₂]
  unfold shell
  apply ite_eq_right
  rintro (h'|h') <;> linarith

@[local simp] lemma at_none (x : ι → Space 1) (y : Space 1) :
    translate x y none = y := zero_add _

@[local simp] lemma at_some (x : ι → Space 1) (y : Space 1) (j : ι) :
    translate x y (some j) = x j + y := rfl

/-- Translating to the first particle turns every subsequent label into a point
of a shorter interval with an occupied left boundary. -/
lemma translate_iff (hf : Repulsive (shell b)) (x : ι → Space 1) (y : Space 1) :
    first none (translate x y) ∧ fits b a L (translate x y) ↔
      (y 0 ∈ Set.Icc (0:ℝ) L ∧ gate b a (y 0)) ∧ fits b true (L-y 0) x := by
  constructor
  · rintro ⟨hm,hx,hp,hg⟩
    refine ⟨⟨by simpa using hx none,fun h => ?_⟩,?_,?_,?_⟩
    · simpa only [as_constant,at_none] using hg h none
    · intro i
      have h₀ := hm (some i)
      have h₁ := (hx (some i)).2
      simp only [at_some,at_none,Pi.add_apply] at h₀ h₁
      exact ⟨by linarith only [h₀],by linarith only [h₁]⟩
    · intro i j h
      simpa only [at_some,add_sub_add_right_eq_sub] using
        hp (some i) (some j) (fun he => h (Option.some.inj he))
    intro _ i
    simpa only [at_some,at_none,add_sub_cancel_right] using
      hp (some i) none (by simp)
  rintro ⟨⟨hy,ha⟩,hx,hp,hg⟩
  refine ⟨?_,?_,?_,?_⟩
  · rintro (_|i)
    · exact le_rfl
    simp only [at_none,at_some,Pi.add_apply]
    exact le_add_of_nonneg_left (hx i).1
  · rintro (_|i)
    · simpa using hy
    simp only [at_some,Pi.add_apply]
    exact ⟨add_nonneg (hx i).1 hy.1,by linarith only [(hx i).2]⟩
  · rintro (_|i) (_|j) h
    · exact (h rfl).elim
    · rw [← neg_sub,hf.even,at_none,at_some,add_sub_cancel_right]
      exact hg rfl _
    · rw [at_none,at_some,add_sub_cancel_right]
      exact hg rfl _
    rw [at_some,at_some,add_sub_add_right_eq_sub]
    exact hp _ _ (fun he => h (congrArg some he))
  intro he
  have hy₀ : shell b y = 0 := by simpa only [as_constant] using ha he
  rintro (_|i)
  · simpa only [at_none] using hy₀
  exact extended (hx i).1 hy.1 (hg rfl i) hy₀

lemma translated (hf : Repulsive (shell b)) (a : Bool) (L : ℝ) (x : ι → Space 1)
    (y : Space 1) :
    least b a L none (translate x y) = step b a L (y 0) * base b true (L-y 0) x := by
  have he := translate_iff (a := a) (L := L) hf x y
  unfold least step base
  rw [← ite_and]
  simp only [he]
  rw [ite_and,ite_mul,one_mul,zero_mul]

end
end MayerRatios.Jacobi.Gap
