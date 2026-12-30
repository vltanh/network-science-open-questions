module

public import DiameterThree.Weights

@[expose] public section

namespace DiameterThree.Robust

open Finset Matrix
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]
variable {G H : SimpleGraph V} {A : Kernel V} {d : ℝ}

/-- Vertices whose closed G-neighborhood contains no endpoint of an H-edge. -/
def remote (G H : SimpleGraph V) : Finset V :=
  univ.filter fun i => H.degree i = 0 ∧ ∀ u, G.Adj i u → H.degree u = 0

lemma mem_remote {i : V} : i ∈ remote G H ↔
    H.degree i = 0 ∧ ∀ u, G.Adj i u → H.degree u = 0 := by
  simp [remote]

lemma start_step {i j : V} (hi : H.degree i = 0) (hij : Step (G ⊔ H) i j) :
    Step G i j := by
  simp only [Step, SimpleGraph.sup_adj] at hij
  rcases hij with h|h|h
  · exact .inl h
  · exact .inr h
  · exact False.elim (h.symm.degree_pos_right.ne' hi)

lemma near_path (h : Model G A d) {i u v j : V}
    (a : Step G i u) (b : Step G u v) (c : Step G v j) : Near A i j := by
  rcases a with rfl|a <;> rcases b with rfl|b <;> rcases c with rfl|c
  · exact .inl rfl
  · exact .inr (.inl (h.hit c))
  · exact .inr (.inl (h.hit b))
  · exact .inr (.inr (.inl (across h.pos h.pos (h.hit b) (h.hit c))))
  · exact .inr (.inl (h.hit a))
  · exact .inr (.inr (.inl (across h.pos h.pos (h.hit a) (h.hit c))))
  · exact .inr (.inr (.inl (across h.pos h.pos (h.hit a) (h.hit b))))
  · exact .inr (.inr (.inr (across h.pos (h.pos.mul h.pos) (h.hit a)
      (across h.pos h.pos (h.hit b) (h.hit c)))))

lemma remote_path (h : Model G A d) (hr : Three (G ⊔ H))
    {i : V} (hi : i ∈ remote G H) (j : V) :
    1 ≤ ball A d i j ∨ 1 ≤ (A * (A * edge H)) i j ∧ 0 < H.degree j := by
  obtain ⟨h₀,h₁⟩ := mem_remote.mp hi
  obtain ⟨u,v,e,f,g⟩ := hr i j
  have a := start_step h₀ e
  have hu : H.degree u = 0 := a.elim (fun eq => eq ▸ h₀) (h₁ u)
  have b := start_step hu f
  have close (c : Step G v j) := (h.cover i j).2 (near_path h a b c)
  simp only [Step, SimpleGraph.sup_adj] at g
  rcases g with g|g|g
  · exact .inl (close (.inl g))
  · exact .inl (close (.inr g))
  have hv := g.symm.degree_pos_right.ne'
  rcases b with rfl|b
  · exact False.elim (hv hu)
  rcases a with rfl|a
  · exact False.elim (hv (h₁ v b))
  exact .inr ⟨across h.pos (h.pos.mul (edge_good H)) (h.hit a)
    (across h.pos (edge_good H) (h.hit b) (edge_hit g)), g.degree_pos_right⟩

lemma remote_cover (h : Model G A d) (hr : Three (G ⊔ H))
    {i j : V} (hi : i ∈ remote G H) (hj : j ∈ remote G H) :
    1 ≤ ball A d i j :=
  (remote_path h hr hi j).resolve_right fun h' => h'.2.ne' (mem_remote.mp hj).1

lemma excluded (h : Model G A d) (H : SimpleGraph V) :
    (#(remote G H)ᶜ : ℝ) ≤ 2 * (#H.edgeFinset : ℝ) * (d+1) := by
  let p : V → ℝ := edge H *ᵥ 1
  have hp : 0 ≤ p := (edge_good H).pos (by intro i; simp)
  have hq := h.pos.pos hp
  have endpoint (i : V) (hi : H.degree i ≠ 0) : 1 ≤ p i := by
    rw [show p = edge H *ᵥ 1 from rfl, edge_row]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
  have bound (i : V) (hi : i ∈ (remote G H)ᶜ) : 1 ≤ (p + A *ᵥ p) i := by
    rw [Pi.add_apply]
    by_cases e : H.degree i = 0
    · have r := mt mem_remote.mpr (mem_compl.mp hi)
      obtain ⟨j,a,b⟩ := not_forall.mp (fun k => r ⟨e,k⟩) |>.imp
        (fun _ h' => not_imp.mp h')
      exact le_add_of_nonneg_of_le (hp i)
        ((one_le_mul_of_one_le_of_one_le (h.hit a) (endpoint j b)).trans (atVec h.pos hp i j))
    exact le_add_of_le_of_nonneg (endpoint i e) (hq i)
  calc
    _ = ∑ _i ∈ (remote G H)ᶜ, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ (remote G H)ᶜ, (p + A *ᵥ p) i := sum_le_sum bound
    _ ≤ total (p + A *ᵥ p) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun i _ _ => add_nonneg (hp i) (hq i))
    _ = _ := by
      rw [total_add, h.toFlat.total, show total p = _ from edge_total H]
      ring

end
end DiameterThree.Robust
