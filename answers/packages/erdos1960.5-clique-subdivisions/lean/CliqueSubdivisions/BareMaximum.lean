module

public import CliqueSubdivisions.BareClique

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions
namespace Bare

/-- Maximum order of a complete graph admitting a subdivision. -/
def tcl {n : ℕ} (S : EdgeSet n) :=
  Nat.findGreatest (fun k => occurs (⊤ : SimpleGraph (Fin k)) S) n

private lemma smaller_clique {n k l : ℕ} {S : EdgeSet n} (hk : k ≤ l)
    (h : occurs (⊤ : SimpleGraph (Fin l)) S) :
    occurs (⊤ : SimpleGraph (Fin k)) S := by
  obtain ⟨L,⟨M⟩⟩ := h
  let e : Fin k ↪ Fin l := Fin.castLEEmb hk
  have he {i j : Fin k} (h : (⊤ : SimpleGraph (Fin k)).Adj i j) :
      (⊤ : SimpleGraph (Fin l)).Adj (e i) (e j) :=
    e.injective.ne h
  refine ⟨L,⟨⟨e.trans M.root, fun _ _ h => M.path _ _ (he h), ?_, ?_⟩⟩⟩
  · exact fun i j h v hv u => M.clear _ _ (he h) v hv (e u)
  intro i j u v h h' x hx hx'
  rcases M.separate _ _ _ _ (he h) (he h') x hx hx' with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨e.injective a, e.injective b⟩
  · exact Or.inr ⟨e.injective a, e.injective b⟩

theorem tcl_iff {n k : ℕ} (S : EdgeSet n) :
    k ≤ tcl S ↔ occurs (⊤ : SimpleGraph (Fin k)) S := by
  let P := fun k => occurs (⊤ : SimpleGraph (Fin k)) S
  constructor
  · intro h
    have h₀ : P 0 :=
      ⟨0, ⟨⟨Fin.castLEEmb (Nat.zero_le n), fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i⟩⟩⟩
    exact smaller_clique h (Nat.findGreatest_spec (P:=P) (Nat.zero_le n) h₀)
  rintro ⟨L,⟨M⟩⟩
  have hk : k ≤ n := by simpa using Fintype.card_le_of_injective _ M.root.injective
  exact Nat.le_findGreatest (P:=P) hk ⟨L,⟨M⟩⟩

theorem maximum_clique (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) (hp : TightProfiles w z) :
    Tendsto (fun n => prob (w n) (fun S =>
      IsGreatest {k : ℕ | 4 ≤ k ∧ hubs (k-1) k S} (tcl S))) atTop (𝓝 1) := by
  have ht := ((clique_supply z w hz hs hg hw hp).add (supply_three z w hz hs hg hw hp)).sub_const 1
  rw [add_sub_cancel_right] at ht
  have hb := band_eventually hz hs hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [hw, hb] with n h b
    have hl := h.law b
    rw [show ∀ x y : ℝ, x+y-1 = x-(1-y) by intros; ring, ← prob_not hl.total, sub_le_iff_le_add]
    apply prob_add hl.nonneg
    intro S hS hbad
    by_contra h₃
    apply hbad
    have he : ∀ k : ℕ, 4 ≤ k → (hubs (k-1) k S ↔ k ≤ tcl S) := by
      rintro (_|k) hk
      · omega
      · exact (hS k (by omega)).symm.trans (tcl_iff S).symm
    have h₄ := (he 4 le_rfl).mp h₃
    exact ⟨⟨h₄, (he _ h₄).mpr le_rfl⟩, fun k hk => (he k hk.1).mp hk.2⟩
  filter_upwards [hw, hb] with n h b
  exact prob_one (h.law b).nonneg (h.law b).total _

theorem uniform_tcl (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) (hp : TightProfiles w z) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ d : ℕ, 3 ≤ d →
      |prob (w n) (fun S => d+1 ≤ tcl S) - tail (Λ n (z n) d) (d+1)| < ε := by
  intro ε hε
  have h₁ := (clique_supply z w hz hs hg hw hp).const_sub 1
  have h₂ := ((supply_three z w hz hs hg hw hp).sub (poisson_three z hz hs hg)).abs
  have h₃ := (full_histogram z w hz hs hw).const_mul 2
  have hu := h₁.add (h₂.add h₃)
  rw [sub_self, abs_zero, mul_zero, add_zero, add_zero] at hu
  filter_upwards [hw, band_eventually hz hs hg, hu.eventually_lt_const hε] with n h b hε'
  intro d hd
  rw [prob_congr (fun S => tcl_iff S)]
  exact (clique_tail_bound (w n) (h.law b) b.pos hd).trans_lt hε'

end Bare
end CliqueSubdivisions
