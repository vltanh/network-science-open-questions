module

public import CliqueSubdivisions.J1MeshDefs
public import CliqueSubdivisions.J1Match

@[expose] public section

namespace CliqueSubdivisions.Arrival

open Filter Topology

theorem mesh_zero (T : ℝ) (k : ℕ) : mesh T k 0 = T/((k:ℝ)+1) := by
  simp [mesh]

theorem mesh_delta (T : ℝ) (k : ℕ) (i : Fin k) :
    mesh T k i.succ - mesh T k i.castSucc = T/((k:ℝ)+1) := by
  unfold mesh
  rw [Fin.val_succ,Fin.val_castSucc,Nat.cast_succ,← sub_div]
  ring

theorem mesh_strict {T : ℝ} (hT : 0 < T) (k : ℕ) : StrictMono (mesh T k) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  rw [← sub_pos,mesh_delta]
  positivity

theorem mesh_pos {T : ℝ} (hT : 0 < T) (k : ℕ) (i : Fin (k+1)) : 0 < mesh T k i := by
  unfold mesh
  positivity

theorem mesh_last (T : ℝ) (k : ℕ) : mesh T k (Fin.last k) = T := by
  rw [mesh,Fin.val_last,mul_div_cancel_left₀ _ (by positivity)]

theorem mesh_small (T : ℝ) : Tendsto (fun k : ℕ => T/((k:ℝ)+1)) atTop (𝓝 0) := by
  exact (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop).const_div_atTop T

theorem match_mesh {r k : ℕ} {T ε : ℝ} {x y : ℝ → Fin r → ℕ}
    (hT : 0 < T) (hε : T/((k:ℝ)+1) ≤ ε) (hx : RegularCount x) (hy : RegularCount y)
    (he : ∀ i, x (mesh T k i) = y (mesh T k i))
    (hf : Fine T k (fun i => y (mesh T k i))) : Matches T ε x y := by
  refine match_grid (mesh T k) (mesh_strict hT k) (mesh_pos hT k _) (mesh_last T k)
    ((mesh_zero T k).le.trans hε) (fun i => (mesh_delta T k i).le.trans hε)
    hx hy he hf.1 ?_ hf.2.2
  obtain ⟨j,hj,hs⟩ := hf.2.1
  exact ⟨j,hj,hs.trans (congrArg y (mesh_last T k))⟩

end CliqueSubdivisions.Arrival
