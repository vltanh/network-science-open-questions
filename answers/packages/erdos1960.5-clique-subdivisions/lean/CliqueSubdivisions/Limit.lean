module

public import CliqueSubdivisions.Poisson

/-! Clique occurrence probabilities from core degree moments and routing. -/

@[expose] public section

namespace CliqueSubdivisions

open Finset
open scoped BigOperators Classical

noncomputable section

open Filter Topology


private theorem compare_events {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (A B C R : Ω → Prop)
    (hi : ∀ x, A x → C x) (hr : ∀ x, C x → R x → A x) :
    prob w (fun x => B x ∧ C x) + prob w R - 1 ≤ prob w A ∧
    prob w A ≤ prob w (fun x => B x ∧ C x) + (1 - prob w B) := by
  unfold prob
  rw [← h1,← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro x _
    have hx := hw x
    have h := hr x
    split_ifs <;> first | linarith | tauto
  · apply sum_le_sum
    intro x _
    have hx := hw x
    have h := hi x
    split_ifs <;> first | linarith | tauto

/-- The upper tail for occurrence in arbitrary finite graph experiments
given gated binomial moments and availability of a router with high probability. -/
theorem clique_limit {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    (w : ∀ n, Ω n → ℝ) (B : ∀ n, Ω n → Prop)
    (G : ∀ n, Ω n → SimpleGraph (Fin n)) (L : ℕ → ℕ) (k : ℕ) (rate : ℝ)
    (hk : 3 ≤ k) (hw : ∀ n x, 0 ≤ w n x) (h1 : ∀ n, ∑ x, w n x = 1)
    (hm : ∀ i, Tendsto (fun n => moment (w n) (B n)
      (fun x => supply (G n x) (k-1)) i) atTop (𝓝 (rate^i / i.factorial)))
    (hr : Tendsto (fun n => prob (w n)
      (fun x => Nonempty (Router (G n x) k (L n)))) atTop (𝓝 1)) :
    Tendsto (fun n => prob (w n)
      (fun x => ∃ l, Contains (⊤ : SimpleGraph (Fin k)) (G n x) l))
      atTop (𝓝 (tail rate k)) := by
  let X (n : ℕ) (x : Ω n) := supply (G n x) (k-1)
  let A (n : ℕ) (x : Ω n) := ∃ l, Contains (⊤ : SimpleGraph (Fin k)) (G n x) l
  let R (n : ℕ) (x : Ω n) := Nonempty (Router (G n x) k (L n))
  have ht := restricted_tail w B X rate hw hm k
  have hb : Tendsto (fun n => prob (w n) (B n)) atTop (𝓝 1) := by
    simpa [prob,moment] using hm 0
  have lo := (ht.add hr).sub_const 1
  have up := ht.add (hb.const_sub 1)
  rw [add_sub_cancel_right] at lo
  rw [sub_self,add_zero] at up
  have h (n : ℕ) := compare_events (w n) (hw n) (h1 n) (A n) (B n)
    (fun x => k ≤ X n x) (R n)
    (by rintro x ⟨l,hp⟩; exact clique_necessary hk hp)
    (by rintro x hc ⟨r⟩; exact ⟨L n,(clique_test _ _ _ hk r).mpr hc⟩)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo up (fun n => (h n).1)
    (fun n => (h n).2)

end

end CliqueSubdivisions
