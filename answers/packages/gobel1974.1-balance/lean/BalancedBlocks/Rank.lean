module

public import BalancedBlocks.Shape

@[expose] public section
open Finset Module Filter
open scoped Classical Topology
noncomputable section

namespace BalancedBlocks

variable {V E C : Type} [Fintype V] [Fintype E] [Fintype C]

private def differential (G : Net V E) : (V → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun := G.grad
  map_add' := by intros; ext; simp only [Net.grad, Pi.add_apply]; ring
  map_smul' := by intros; ext; simp [Net.grad, mul_sub]

/-- A connected graph has the expected circulation dimension. See `thm:rank`. -/
theorem rank_formula (G : Net V E) [Nonempty V] (h : G.Connected) :
    Fintype.card E + 1 = Fintype.card V + finrank ℝ G.cycles := by
  let D := differential G
  let t := Classical.arbitrary V
  have ker : D.ker = Submodule.span ℝ {(1 : V → ℝ)} := by
    ext u
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hu
      have eq : ∀ e, u (G.src e) = u (G.dst e) :=
        fun e => sub_eq_zero.mp (congrFun hu e)
      exact ⟨u t, funext fun x => by simpa using h u eq t x⟩
    · rintro ⟨a, rfl⟩
      ext e
      simp [D, differential, Net.grad]
  let J : (E → ℝ) →ₗ[ℝ] Dual ℝ (E → ℝ) := dotProductBilin ℝ ℝ
  have onto : J.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    exact funext (zero_squares (f := z) (LinearMap.congr_fun hz z))
  have null : (D.dualMap.comp J).ker = G.cycles := by
    ext z
    rw [LinearMap.mem_ker]
    exact ⟨fun hz u => LinearMap.congr_fun hz u,
      fun hz => LinearMap.ext (fun u => hz u)⟩
  have d := D.finrank_range_add_finrank_ker
  have j := (D.dualMap.comp J).finrank_range_add_finrank_ker
  rw [ker, finrank_span_singleton one_ne_zero, finrank_pi] at d
  rw [null, LinearMap.range_comp_of_range_eq_top _ onto,
    LinearMap.finrank_range_dualMap_eq_finrank_range, finrank_pi] at j
  omega

end BalancedBlocks
