module

public import OddDiameter.Distances

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter

variable {V : Type*} {G : V → Finset V} {H : Finset V} {x y z : V} {m n k T t : ℕ}

namespace Flower

def lengths (q k a : ℕ) : Option (Option (Fin q)) → ℕ
  | none => k+1
  | some none => a
  | some (some _) => k

lemma total (q k a : ℕ) : (∑ i, lengths q k a i) = k+1 + (a + q*k) := by
  rw [Fintype.sum_option, Fintype.sum_option]
  simp [lengths]

end Flower

theorem attain (hk : 2 ≤ k) (hm : 2*k+1 < m) :
    ∃ (W : Type) (_ : Fintype W) (A : W → Finset W),
      Fintype.card W = m ∧ (∀ a, a ∉ A a) ∧ Within A (2*k+1) ∧ ¬ Ordinary A (2*k) ∧
      size A = m + (m-3)/k ∧ HasRun A k := by
  let q := (m-3)/k - 1
  let a := (m-3)%k + 1
  have ht : 0 < k := by omega
  have he : 1 ≤ (m-3)/k := (Nat.le_div_iff_mul_le ht).mpr (by omega)
  have hs : q+1 = (m-3)/k := by unfold q; omega
  have ha : 0 < a := by unfold a; omega
  have hb : a ≤ k := by unfold a; have := Nat.mod_lt (m-3) ht; omega
  let D := Flower.lengths q k a
  have hd : D none = k+1 := rfl
  have hp : ∀ i, 0 < D i := by
    rintro (_|(_|u)) <;> simp [D, Flower.lengths, ht, ha]
  have hu : ∀ i, i ≠ none → D i ≤ k := by
    rintro (_|(_|u)) <;> simp [D, Flower.lengths, hb]
  have hm' : (∑ i, D i) + 1 = m := by
    have h₀ := Nat.div_add_mod (m-3) k
    rw [← hs, Nat.mul_add, Nat.mul_one, Nat.mul_comm k q] at h₀
    rw [show (∑ i, D i) = _ from Flower.total q k a]
    unfold a
    omega
  refine ⟨Flower.Vertex D, inferInstance, Flower.graph D, (Flower.order D).trans hm',
    Flower.simple hp, Flower.within (by omega) none hd hu, ?_, ?_, ?_⟩
  · by_cases hq : q = 0
    · have h₁ : a = k := by
        have h₂ := Flower.total q k a
        change (∑ i, Flower.lengths q k a i) + 1 = m at hm'
        rw [h₂, hq, zero_mul] at hm'
        omega
      exact Flower.exact_distance (D := D) (d := none) (a := some none)
        (by omega : 1 ≤ k) hd h₁ (by simp)
    exact Flower.exact_distance (D := D) (d := none) (a := some (some ⟨0, by omega⟩))
      (by omega : 1 ≤ k) hd rfl (by simp)
  · rw [Flower.arc_count hp, Fintype.card_option, Fintype.card_option, Fintype.card_fin]
    omega
  · exact ⟨_, _, Flower.follow D none (s := 0) (t := k) (by omega)⟩

variable [Fintype V]

theorem optimum (hk : 2 ≤ k) (h : Budget G (2*k+1)) (hl : ∀ a, a ∉ G a)
    (hm : 2*k+1 < Fintype.card V)
    (hr : k = 2 ∨ HasRun G k ∨ HasRun (rev G) k ∨
      2*k*(2*k+2)*moore (2*k+2) (2*k+1) ≤ Fintype.card V) :
    Fintype.card V + (Fintype.card V - 3)/k ≤ size G := by
  have he := excess_size h.enlarge
  have ha : Fintype.card V ≤ k * excess G + k+2 := by
    rcases hr with hr|hr|hr|hr
    · subst k
      have ht := diameter_five h hl hm
      omega
    · exact long_run hk h hm hr
    · exact either_run hk h hm (.inr hr)
    · exact eventual hk h hm hr
  have ht : (Fintype.card V - 3)/k ≤ excess G := by
    apply (Nat.div_le_iff_le_mul (by omega : 0 < k)).mpr
    rw [Nat.mul_comm]
    omega
  omega

lemma long_exclusion (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (hm : k*(k+1)+3 ≤ Fintype.card V)
    (hp : size G ≤ Fintype.card V + (Fintype.card V-3)/k) :
    ¬ HasRun G (k+2) := by
  intro hr
  have hu := run_bound h (by nlinarith : 2*k+1 < Fintype.card V) hr
  rw [show 2*k+1-(k+2) = k-1 by omega] at hu
  have he := excess_size h.enlarge
  let q := (Fintype.card V - 3)/k
  have h₁ : k+1 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by rw [Nat.mul_comm]; omega)
  have h₂ : q*k ≤ Fintype.card V-3 := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp le_rfl
  have h₃ := Nat.mul_le_mul_left (k-1) (show excess G ≤ q by unfold q; omega)
  have h₄ : (k-1)*q + q = q*k := by
    rw [← Nat.succ_mul, show (k-1).succ = k by omega, Nat.mul_comm]
  omega

theorem optimal_runs (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (hb : 2*k*(2*k+2)*moore (2*k+2) (2*k+1) ≤ Fintype.card V)
    (hp : size G ≤ Fintype.card V + (Fintype.card V - 3)/k) :
    (HasRun G k ∨ HasRun (rev G) k) ∧ ¬ HasRun G (k+2) ∧ ¬ HasRun (rev G) (k+2) := by
  have h₀ : 1 ≤ moore (2*k+2) (2*k+1) := by rw [moore_succ]; omega
  have h₁ := Nat.mul_le_mul_left (2*k*(2*k+2)) h₀
  rw [Nat.mul_one] at h₁
  have hm : k*(k+1)+3 ≤ Fintype.card V := by nlinarith
  have hp' : size (rev G) ≤ Fintype.card V + (Fintype.card V - 3)/k := by rwa [rev_size]
  refine ⟨?_, long_exclusion hk h hm hp, long_exclusion hk h.reverse hm hp'⟩
  by_contra ha
  have ht := large_no_run hk h hb ha
  have he := excess_size h.enlarge
  have hs := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp
    (show excess G ≤ (Fintype.card V - 3)/k by omega)
  rw [Nat.mul_comm] at hs
  omega

end OddDiameter
