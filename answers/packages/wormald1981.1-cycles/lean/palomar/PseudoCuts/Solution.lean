module

public import PseudoCuts.Threshold

public section
open Finset
open scoped Classical
open PseudoCuts

namespace PseudoCutsChallenge

theorem switch {V : Type} [Fintype V] {d : V → ℕ} {R : ℕ}
    (hd : ∀ i, d i ≤ R) (u v : V) :
    (∑ i, d i) * #((graphs d).filter fun G ↦ 0 < G u v) ≤ (R ^ 3 + 2) * #(graphs d) := by
  exact PseudoCuts.switch hd u v

theorem envelope (R : ℕ) :
    ∃ B : ℕ, ∀ {V : Type} [Fintype V] (d : V → ℕ), (∀ i, d i ≤ R) →
      Even (∑ i, d i) →
      let N := ∑ i, d i
      let A := #(graphs d) * ∏ i, (d i).factorial
      N.factorial ≤ (N + 1) * A ^ 2 ∧ A ^ 2 ≤ (N + 1) ^ B * N.factorial := by
  exact PseudoCuts.envelope R

theorem transfer (R k : ℕ) :
    ∃ C N : ℕ, ∀ {V : Type} [Fintype V] (d : V → ℕ), (∀ i, 3 ≤ d i ∧ d i ≤ R) →
      N ≤ Fintype.card V →
      Fintype.card V * #((graphs d).filter fun G ↦ ¬Predicts G k) ≤ C * #(graphs d) := by
  exact PseudoCuts.transfer R k

theorem regular (r k : ℕ) (hr : 3 ≤ r) :
    ∃ C N : ℕ, ∀ (n : ℕ), N ≤ n →
      let F := graphs (fun _ : Fin n ↦ r)
      n * #(F.filter fun G ↦ ¬((Vertex G r ↔ Simple G) ∧
        (CyclicEdge G k ↔ Girth G ((k + (r - 2) - 1) / (r - 2))) ∧
        (CyclicVertex G k ↔ Girth G ((k + (r - 2) - 1) / (r - 2))))) ≤ C * #F := by
  exact PseudoCuts.regular r k hr

theorem lowThreshold (R : ℕ) :
    ∃ C N : ℕ, ∀ {V : Type} [Fintype V] (d : V → ℕ) (r : ℕ), 3 ≤ r →
      (∀ i, r ≤ d i ∧ d i ≤ R) → N ≤ Fintype.card V →
      let L := #(univ.filter fun i ↦ d i ≤ r + 1)
      let B := #((graphs d).filter fun G ↦ ¬Vertex G r)
      L * #(graphs d) ≤ (R + 1) * Fintype.card V * B ∧
      Fintype.card V * B ≤ C * (1 + L) * #(graphs d) := by
  exact PseudoCuts.lowThreshold R

end PseudoCutsChallenge
