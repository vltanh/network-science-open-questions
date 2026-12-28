module

public import KernelParity.Factor
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace KernelParity


/-- A directed cycle with one extra loop everywhere and k further loops at zero. -/
def exampleGraph (n k : ℕ) : Graph (n+1) := fun i j =>
  (if j = finRotate (n+1) i then 1 else 0) +
  (if j = i then 1 + (if i = 0 then k else 0) else 0)

lemma example_out {n k : ℕ} (i : Fin (n+1)) :
    outdeg (exampleGraph n k) i = 2 + (if i = 0 then k else 0) := by
  unfold outdeg exampleGraph
  rw [sum_add_distrib]
  simp
  omega

lemma example_in {n k : ℕ} (j : Fin (n+1)) :
    indeg (exampleGraph n k) j = 2 + (if j = 0 then k else 0) := by
  unfold indeg exampleGraph
  rw [sum_add_distrib,Equiv.sum_comp (finRotate (n+1)) (fun i => if j = i then (1 : ℕ) else 0)]
  simp
  omega

lemma example_mixed {n k : ℕ} (i : Fin (n+1)) : Mixed (exampleGraph n k) i := by
  rw [Mixed,example_in,example_out]
  omega

lemma example_strong (n k : ℕ) : Strong (exampleGraph n k) := by
  intro P hp
  have step : ∀ i, P i → P (finRotate (n+1) i) := by
    intro i hi
    exact hp i _ (by unfold exampleGraph; rw [ite_eq_left rfl]; omega) hi
  have next : ∀ i : Fin n, P i.castSucc → P i.succ := by
    intro i hi
    have he : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    exact he ▸ step i.castSucc hi
  have zero : ∀ i, P i → P 0 := by
    refine Fin.reverseInduction ?_ ?_
    · simpa only [finRotate_last] using step (Fin.last n)
    · exact fun i h hi => h (next i hi)
  intro i j hi
  exact Fin.induction (zero i hi) next j

lemma example_kernel {n r : ℕ} (h : n+1 ≤ r) : Kernel r (exampleGraph n (r-(n+1))) := by
  refine ⟨fun i => ?_,example_strong _ _,?_⟩
  · rw [example_in,example_out]
    omega
  unfold arcs
  simp only [example_out,sum_add_distrib]
  simp
  omega

lemma build_kernel {r : ℕ} (n : ℕ) (hn : 0 < n) (hnr : n < 2*r) :
    ∃ G : Graph n, Kernel r G ∧ ∀ i, i.val < 2*r-n → Mixed G i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n+1 ≤ r
    · exact ⟨_,example_kernel he,fun i _ => example_mixed i⟩
    obtain ⟨G,hg,hm⟩ := ih (by omega) (by omega)
    let x : Fin n := ⟨2*r-(n+1),by omega⟩
    have hx := hm x (by dsimp [x]; omega)
    let y := Fin.last n
    refine ⟨expand G x y,(split_kernel G x y).mpr ⟨hg,hx⟩,?_⟩
    refine Fin.succAboveCases y ?_ ?_
    · dsimp [y]
      omega
    intro i hi
    have hi' : i.val < 2*r-(n+1) := by simpa [y,Fin.succAbove_last] using hi
    have hne : i ≠ x := by
      intro e
      rw [e] at hi'
      exact lt_irrefl _ hi'
    rw [Mixed,indeg_old,outdeg_old,ite_eq_right hne]
    exact hm i (by omega)

/-- Every interior order occurs with the least anchor mixed. See `lem:witness`. -/
theorem high_exists {n r : ℕ} (hn : 0 < n) (hnr : n < 2*r) :
    ∃ G : Graph n, Kernel r G ∧ High G := by
  obtain ⟨G,hg,hm⟩ := build_kernel n hn hnr
  let u : Fin n := ⟨0,hn⟩
  have hx := hm u (by dsimp [u]; omega)
  exact ⟨G,hg,u,⟨Or.inl hx,fun i _ => Nat.zero_le i.val⟩,hx⟩

lemma weight_pos {n : ℕ} (G : Graph n) : 0 < weight G := by
  unfold weight
  apply inv_pos.mpr
  exact prod_pos fun _ _ => prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)

/-- All coefficients in the proposed expansion are strictly positive. See `cor:positive`. -/
theorem positive {r d : ℕ} (hd : d < 2*r-1) : 0 < s r d := by
  unfold s highMass
  obtain ⟨G,hg⟩ := high_exists (n := 2*r-1-d) (r := r) (by omega) (by omega)
  exact div_pos (sum_pos' (fun g _ => (weight_pos g).le)
    ⟨G,mem_high.mpr hg,weight_pos G⟩) (Nat.cast_pos.mpr (Nat.factorial_pos _))

end KernelParity
