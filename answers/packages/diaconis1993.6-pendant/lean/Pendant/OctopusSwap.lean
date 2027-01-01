module

public import Pendant.Tag

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant.Octopus

variable {V : Type} [DecidableEq V]

/-- Interchange the occupation bits at two sites. -/
def flipSites (i j : V) (A : Finset V) : Finset V :=
  A.map (Equiv.swap i j).toEmbedding

lemma mem_flip (i j z : V) (A : Finset V) :
    z ∈ flipSites i j A ↔ Equiv.swap i j z ∈ A :=
  mem_map_equiv

lemma flip_symm (i j : V) : flipSites i j = flipSites j i := by
  funext A
  rw [flipSites, Equiv.swap_comm, flipSites]

lemma flip_flip (i j : V) (A : Finset V) :
    flipSites i j (flipSites i j A) = A := by
  ext z
  rw [mem_flip, mem_flip, Equiv.swap_apply_self]

lemma flip_same {i j : V} {A : Finset V} (h : i ∈ A ↔ j ∈ A) :
    flipSites i j A = A := by
  ext z
  rw [mem_flip]
  by_cases hi : z = i
  · simpa [hi] using h.symm
  by_cases hj : z = j
  · simpa [hj] using h
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

lemma flip_move {i j : V} {A : Finset V} (hi : i ∈ A) (hj : j ∉ A) :
    flipSites i j A = insert j (A.erase i) := by
  have hij : i ≠ j := by rintro rfl; contradiction
  ext z
  rw [mem_flip, mem_insert, mem_erase]
  by_cases zi : z = i
  · simp [zi, hij, hj]
  by_cases zj : z = j
  · simp [zj, hi]
  rw [Equiv.swap_apply_of_ne_of_ne zi zj]
  simp [zi, zj]

private lemma flip_cycle {i x j : V} (hi : i ≠ x) (hj : j ≠ x) (hij : i ≠ j)
    (A : Finset V) : flipSites i x (flipSites x j A) = flipSites i j (flipSites i x A) := by
  ext z
  simp only [mem_flip]
  by_cases zi : z = i
  · simp [zi, Equiv.swap_apply_of_ne_of_ne hij.symm hj]
  by_cases zj : z = j
  · simp [zj, Equiv.swap_apply_of_ne_of_ne hij.symm hj]
  by_cases zx : z = x
  · simp [zx, Equiv.swap_apply_of_ne_of_ne hi hij,
      Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm]
  rw [Equiv.swap_apply_of_ne_of_ne zi zx, Equiv.swap_apply_of_ne_of_ne zx zj,
    Equiv.swap_apply_of_ne_of_ne zi zj, Equiv.swap_apply_of_ne_of_ne zi zx]

private lemma flip_comm {i j k l : V} (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (A : Finset V) : flipSites i j (flipSites k l A) = flipSites k l (flipSites i j A) := by
  ext z
  simp only [mem_flip]
  by_cases zi : z = i
  · simp [zi, Equiv.swap_apply_of_ne_of_ne hik hil, Equiv.swap_apply_of_ne_of_ne hjk hjl]
  by_cases zj : z = j
  · simp [zj, Equiv.swap_apply_of_ne_of_ne hik hil, Equiv.swap_apply_of_ne_of_ne hjk hjl]
  by_cases zk : z = k
  · simp [zk, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
      Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm]
  by_cases zl : z = l
  · simp [zl, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
      Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm]
  rw [Equiv.swap_apply_of_ne_of_ne zi zj, Equiv.swap_apply_of_ne_of_ne zk zl,
    Equiv.swap_apply_of_ne_of_ne zi zj]

/-- Difference across the transposition of i and j. -/
def diff (i j : V) (f : Finset V → ℝ) (A : Finset V) := f A - f (flipSites i j A)

lemma diff_symm (i j : V) : diff i j = diff j i := by
  funext f A
  rw [diff, flip_symm, diff]

lemma diff_comm {i j k l : V} (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (f : Finset V → ℝ) : diff i j (diff k l f) = diff k l (diff i j f) := by
  funext A
  simp only [diff, flip_comm hik hil hjk hjl]
  ring

/-- In any triple of sites, some pair has equal occupation. -/
lemma diff_triangle {i j x : V} (hi : i ≠ x) (hj : j ≠ x) (hij : i ≠ j)
    (f : Finset V → ℝ) (A : Finset V) :
    diff i j f A =
      diff x j f (flipSites i x A) + diff i x f (flipSites x j A) := by
  have h₁ := flip_cycle hi hj hij A
  have h₂ := flip_cycle hj hi hij.symm A
  rw [flip_symm j x, flip_symm x i, flip_symm j i] at h₂
  by_cases hix : i ∈ A ↔ x ∈ A
  · rw [flip_same hix] at h₁
    simp only [diff, flip_same hix, h₁]
    ring
  by_cases hxj : x ∈ A ↔ j ∈ A
  · rw [flip_same hxj] at h₂
    simp only [diff, flip_same hxj, h₂]
    ring
  have hA : i ∈ A ↔ j ∈ A := by tauto
  have h₃ := flip_cycle hij hj.symm hi A
  have h₄ := flip_cycle hij.symm hi.symm hj A
  rw [flip_symm j x, flip_same hA] at h₃
  rw [flip_symm j i, flip_symm j x, flip_same hA] at h₄
  simp only [diff, flip_same hA, h₁, h₂, h₃, h₄, sub_self, add_zero]

variable [Fintype V]

lemma sum_flip (r : ℕ) (i j : V) (g : Finset V → ℝ) :
    (∑ A ∈ layer V r, g (flipSites i j A)) = ∑ A ∈ layer V r, g A := by
  have h (A : Finset V) (hA : A ∈ layer V r) : flipSites i j A ∈ layer V r := by
    rw [mem_layer, flipSites, card_map, mem_layer.mp hA]
  exact sum_nbij' (flipSites i j) (flipSites i j) h h (fun A _ => flip_flip i j A)
    (fun A _ => flip_flip i j A) (fun _ _ => rfl)

def bracket (r : ℕ) (f g : Finset V → ℝ) := ∑ A ∈ layer V r, f A * g A

omit [DecidableEq V] in
lemma bracket_symm (r : ℕ) (f g : Finset V → ℝ) : bracket r f g = bracket r g f :=
  sum_congr rfl fun _ _ => mul_comm _ _

lemma diff_adjoint (r : ℕ) (i j : V) (f g : Finset V → ℝ) :
    bracket r (diff i j f) g = bracket r f (diff i j g) := by
  simp only [bracket, diff, sub_mul, mul_sub, sum_sub_distrib]
  have h := sum_flip r i j (fun A => f A * g (flipSites i j A))
  simp only [flip_flip] at h
  rw [h]

lemma diff_sq (r : ℕ) (i j : V) (f g : Finset V → ℝ) :
    bracket r (diff i j f) (diff i j g) = 2 * bracket r f (diff i j g) := by
  rw [diff_adjoint, bracket, bracket, mul_sum]
  apply sum_congr rfl
  intro A _
  simp only [diff, flip_flip]
  ring

lemma diff_energy (r : ℕ) (i j : V) (f : Finset V → ℝ) :
    bracket r f (diff i j f) = moveEnergy r f i j := by
  have h : bracket r (diff i j f) (diff i j f) = moveEnergy r f i j + moveEnergy r f j i := by
    rw [bracket, moveEnergy, moveEnergy, sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro A _
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · simp [hi, hj, diff, flip_same (show i ∈ A ↔ j ∈ A by simp [hi, hj])]
    · simp [hi, hj, diff, flip_move hi hj, sq]
    · simp [hi, hj, diff, flip_symm i j, flip_move hj hi, sq]
    · simp [hi, hj, diff, flip_same (show i ∈ A ↔ j ∈ A by simp [hi, hj])]
  rw [diff_sq, moveEnergy_symm r f j i] at h
  linarith only [h]

/-- Mixed energy of two transpositions with a common site. -/
lemma diff_overlap (r : ℕ) (f : Finset V → ℝ) {i j x : V}
    (hi : i ≠ x) (hj : j ≠ x) (hij : i ≠ j) :
    2 * bracket r (diff x i f) (diff x j f) =
      moveEnergy r f x i + moveEnergy r f x j - moveEnergy r f i j := by
  have h : 2 * bracket r (diff x i f) (diff x j f) =
      bracket r (diff x i f) (diff x j f) + bracket r (diff x j f) (diff x i f) := by
    rw [bracket_symm r (diff x j f), two_mul]
  rw [h, diff_adjoint, diff_adjoint,
    ← diff_energy, ← diff_energy, ← diff_energy, diff_symm x i]
  simp only [bracket, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro A _
  rw [diff_triangle hi hj hij f A]
  simp only [diff]
  ring

end Pendant.Octopus
