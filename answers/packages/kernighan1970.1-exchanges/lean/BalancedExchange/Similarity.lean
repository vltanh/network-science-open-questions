module

public import BalancedExchange.Stability

@[expose] public section
open Finset
namespace BalancedExchange

variable {V : Type} {h w : V → V → ℝ}

/-- A nonnegative similarity with transitive upper level sets. -/
structure Similar (h : V → V → ℝ) : Prop where
  symm : ∀ u v, h u v = h v u
  pos : ∀ u v, u ≠ v → 0 ≤ h u v
  tri : ∀ u v s, u ≠ v → u ≠ s → v ≠ s → min (h u s) (h v s) ≤ h u v

theorem Similar.lower (s : Similar h) (m : ℝ) :
    Similar fun u v => max (h u v - m) 0 := by
  refine ⟨fun u v => by rw [s.symm u v], fun u v _ => le_max_right _ _, ?_⟩
  intro u v t uv ut vt
  rcases min_le_iff.mp (s.tri u v t uv ut vt) with l | l
  · exact min_le_of_left_le (max_le_max (sub_le_sub_right l m) le_rfl)
  · exact min_le_of_right_le (max_le_max (sub_le_sub_right l m) le_rfl)

variable [DecidableEq V] [Fintype V]

noncomputable def cluster (h : V → V → ℝ) (u : V) : Finset V :=
  univ.filter fun v => u = v ∨ 0 < h u v

theorem mem_cluster {u v : V} : v ∈ cluster h u ↔ u = v ∨ 0 < h u v := by
  simp [cluster]

theorem cluster_eq (s : Similar h) {u v : V} (mem : v ∈ cluster h u) :
    cluster h u = cluster h v := by
  have inc {a b : V} (h1 : 0 < h a b) (ne : a ≠ b) : cluster h a ⊆ cluster h b := by
    intro x hx
    apply mem_cluster.mpr
    rcases eq_or_ne b x with rfl | bx
    · exact Or.inl rfl
    rcases mem_cluster.mp hx with rfl | h2
    · exact Or.inr (by rwa [s.symm])
    by_cases ax : a = x
    · exact Or.inr (by rw [← ax, s.symm]; exact h1)
    apply Or.inr
    have le := s.tri b x a bx (Ne.symm ne) (Ne.symm ax)
    rw [s.symm b a, s.symm x a] at le
    exact lt_of_lt_of_le (lt_min h1 h2) le
  by_cases eq : u = v
  · rw [eq]
  have pos := (mem_cluster.mp mem).resolve_left eq
  exact Subset.antisymm (inc pos eq) (inc (by rwa [s.symm]) (Ne.symm eq))

noncomputable def classes (h : V → V → ℝ) : Finset (Finset V) :=
  univ.image (cluster h)

theorem class_of (s : Similar h) {S : Finset V} (hs : S ∈ classes h) {u : V}
    (hu : u ∈ S) : S = cluster h u := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hs
  exact cluster_eq s hu

def Close (h : V → V → ℝ) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 0 < h x y

theorem class_close (s : Similar h) {S : Finset V} (hs : S ∈ classes h) : Close h S := by
  intro x hx y hy ne
  rw [class_of s hs hx] at hy
  exact (mem_cluster.mp hy).resolve_left ne

theorem inside_class (s : Similar h) {S T : Finset V} (hs : S ∈ classes h)
    (ht : Close h T) : T ⊆ S ∨ Disjoint S T := by
  by_cases disj : Disjoint S T
  · exact Or.inr disj
  obtain ⟨u, hu, ut⟩ := not_disjoint_iff.mp disj
  rw [class_of s hs hu]
  exact Or.inl fun x hx => mem_cluster.mpr (or_iff_not_imp_left.mpr fun ne => ht u ut x hx ne)

theorem class_penalty (s : Similar h) (u v : V) (ne : u ≠ v) (m : ℝ) :
    (∑ S ∈ classes h, if u ∈ S ∧ v ∈ S then m else 0) =
    if 0 < h u v then m else 0 := by
  have mem : cluster h u ∈ classes h := mem_image_of_mem _ (mem_univ u)
  rw [sum_eq_single_of_mem _ mem]
  · simp [mem_cluster, ne]
  · intro S hs other
    split
    · rename_i h'
      exact (other (class_of s hs h'.1)).elim
    · rfl

end BalancedExchange
