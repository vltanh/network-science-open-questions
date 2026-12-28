module

public import FiniteSpectrum.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiniteSpectrum

variable {X : Type} [Fintype X] {P : Kernel X} {μ : X → ℝ}

lemma Stationary.const (hp : Stationary P μ) (a : ℝ) (x : X) :
    P (fun _ => a) x = a := by
  simpa [hp.one] using hp.mul a (fun _ => 1) x

lemma Stationary.sum {Y : Type} [Fintype Y] (hp : Stationary P μ)
    (f : Y → X → ℝ) (x : X) :
    P (fun y => ∑ z, f z y) x = ∑ z, P (f z) x := by
  suffices ∀ s : Finset Y, P (fun y => ∑ z ∈ s, f z y) x = ∑ z ∈ s, P (f z) x from
    this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [hp.const]
  | @insert z s hz ih => simp only [sum_insert hz, hp.add, ih]

lemma Stationary.flow (hp : Stationary P μ) {g : X → ℝ} (hg : Binary g) :
    0 ≤ energy P μ g g := by
  apply sum_nonneg
  intro x _
  apply mul_nonneg (hp.pos x).le
  rcases hg x with hx|hx
  · rw [hx, zero_mul]
  · rw [hx, one_mul]
    apply sub_nonneg.mpr
    rw [← hp.one x]
    exact hp.mono (by intro i; rcases hg i with h|h <;> simp [h]) x

lemma box {g f : X → ℝ} (hp : Stationary P μ) (hg : Binary g)
    {a b : ℝ} (hl : ∀ x, a ≤ f x) (hu : ∀ x, f x ≤ b) :
    energy P μ g f ≤ (b-a) * energy P μ g g := by
  let t := fun i => g i * (f i - b)
  have ht (x : X) : g x * (f x - P f x) ≤
      (b-a) * (g x * (g x - P g x)) + (t x - P t x) := by
    rcases hg x with hx|hx
    · have h := hp.mono (f := t) (g := fun _ => 0) (by
        intro z
        dsimp [t]
        rcases hg z with hz|hz <;> rw [hz] <;> linarith [hu z]) x
      rw [hp.const] at h
      simp only [hx, zero_mul, t] at *
      linarith
    · have h := hp.mono (f := fun i => t i + (b-a)*g i + a) (g := f) (by
        intro z
        dsimp [t]
        rcases hg z with hz|hz <;> rw [hz] <;> linarith [hl z]) x
      rw [hp.add, hp.add, hp.mul, hp.const] at h
      unfold t at *
      rw [hx]
      linarith
  unfold energy
  have z : ∑ x, μ x * (t x - P t x) = 0 := by
    simp only [mul_sub, sum_sub_distrib]
    exact sub_eq_zero.mpr (hp.inv t).symm
  rw [← add_zero ((b-a) * _), ← z, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  specialize ht x
  convert mul_le_mul_of_nonneg_left ht (hp.pos x).le using 1
  ring

/-- Control the cut functional by the range of a test function. `lem:span` -/
theorem spanBound {X : Type} [Fintype X] {P : Kernel X} {μ g f : X → ℝ}
    (hp : Stationary P μ) (hg : Binary g) {L : ℝ} (hf : ∀ x y, f x - f y ≤ L) :
    energy P μ g f ≤ L * energy P μ g g := by
  let : Nonempty X := by
    by_contra! h
    have h' := hp.norm
    simp at h'
  obtain ⟨x,_,hx⟩ := univ.exists_min_image f univ_nonempty
  obtain ⟨y,_,hy⟩ := univ.exists_max_image f univ_nonempty
  exact (box hp hg (fun i => hx i (mem_univ _)) (fun i => hy i (mem_univ _))).trans
    (mul_le_mul_of_nonneg_right (hf y x) (hp.flow hg))

/-- Sum the singleton inequalities. `thm:trace` -/
theorem traceLower {X : Type} [Fintype X] {P : Kernel X} {μ : X → ℝ} {k : ℝ}
    (hp : Stationary P μ) (hk : lower P μ k) :
    ((Fintype.card X : ℝ) - 1) * k ≤ exitSum P := by
  have h (x : X) : k * (1 - μ x) ≤ 1 - P (spot x) x := by
    have hb : Binary (spot x) := by intro y; unfold spot; split <;> simp
    have a := hk (spot x) hb
    have hm : avg μ (spot x) = μ x := by simp [avg, spot]
    have hh : energy P μ (spot x) (spot x) = μ x * (1 - P (spot x) x) := by
      rw [energy, sum_eq_single x]
      · simp [spot]
      · intro y _ hn
        simp [spot, hn]
      · simp
    rw [spread, hm, hh, ← mul_assoc, mul_comm k, mul_assoc] at a
    exact (mul_le_mul_iff_right₀ (hp.pos x)).mp a
  have hh := sum_le_sum (s := univ) fun i _ => h i
  rw [← mul_sum, sum_sub_distrib, hp.norm, sum_const, card_univ, nsmul_eq_mul,
    mul_one, mul_comm] at hh
  exact hh

end FiniteSpectrum
