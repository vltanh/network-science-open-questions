module

public import BalancedBlocks.Compression

@[expose] public section
open Finset Module Filter
open scoped Classical Topology
noncomputable section

namespace BalancedBlocks

variable {V E C : Type} [Fintype V] [Fintype E] [Fintype C]

omit [Fintype C] in
theorem mass_pos {a : E → C} (onto : Function.Surjective a) (i : C) : 0 < mass a i := by
  obtain ⟨e, he⟩ := onto i
  unfold mass
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩⟩)

theorem collect (a : E → C) (f : C → ℝ) : ∑ i, mass a i * f i = ∑ e, f (a e) := by
  have eq (i : C) : mass a i = ∑ e, if a e = i then (1 : ℝ) else 0 := (sum_boole _ _).symm
  simp only [eq, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by simp [ite_mul]

namespace Drawing

variable {G : Net V E} {Z : Submodule ℝ (C → ℝ)} {a : E → C} {s : E → ℝ}

omit [Fintype C] in
theorem rank [Nonempty V] (D : Drawing G Z a s) (h : G.Connected) :
    finrank ℝ Z = finrank ℝ G.cycles :=
  Nat.add_left_cancel (D.order.symm.trans (rank_formula G h))

omit [Fintype C] in
theorem exhaustive [Nonempty V] (D : Drawing G Z a s) (h : G.Connected) :
    ∀ z ∈ G.cycles, ∃ y ∈ Z, liftRows a s y = z := by
  have inj : Function.Injective (liftRows a s) := by
    intro x y eq
    funext i
    obtain ⟨e, rfl⟩ := D.onto i
    have nz : s e ≠ 0 := by
      intro no
      have p := D.signs e
      simp [no] at p
    exact mul_left_cancel₀ nz (congrFun eq e)
  have sub : Z.map (liftRows a s) ≤ G.cycles := by
    rintro _ ⟨y, hy, rfl⟩
    exact D.localFlow _ hy
  have dim := (Submodule.equivMapOfInjective _ inj Z).finrank_eq
  have all := Submodule.eq_of_le_of_finrank_eq sub (dim.symm.trans (D.rank h))
  exact fun _ hz => Submodule.mem_map.mp (all.symm ▸ hz)

theorem pairing (D : Drawing G Z a s) (x y : C → ℝ) :
    ∑ i, mass a i * x i * y i = ∑ e, liftRows a s x e * liftRows a s y e := by
  simp_rw [mul_assoc]
  rw [collect]
  refine sum_congr rfl fun e _ => ?_
  change x (a e) * y (a e) = s e * x (a e) * (s e * y (a e))
  calc
    _ = s e ^ 2 * (x (a e) * y (a e)) := by rw [D.signs, one_mul]
    _ = _ := by ring

omit [Fintype C] in
theorem nontrivial [Nonempty E] (D : Drawing G Z a s) (T : Template Z) : G.cycles ≠ ⊥ := by
  let e := Classical.arbitrary E
  obtain ⟨x, hx, y, _, prod⟩ := T.isolate (a e)
  have ne : x (a e) ≠ 0 := by
    intro no
    have at_e := prod (a e)
    simp [no] at at_e
  intro zero
  have hx' : liftRows a s x ∈ (⊥ : Submodule ℝ (E → ℝ)) := zero ▸ D.localFlow x hx
  have vanish : s e * x (a e) = 0 := congrFun (show liftRows a s x = 0 from hx') e
  have hs := (mul_eq_zero.mp vanish).resolve_right ne
  have norm := D.signs e
  simp [hs] at norm

end Drawing

end BalancedBlocks
