module

public import PortCurve.Move

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace PortCurve


variable {X : Type} [MetricSpace X]

theorem clean_ind (h : ∀ p : X, Bound p 3) (s F : Set X)
    (cl : IsClosed F) (away : Disjoint (frontier s) F) {b : ℕ} (bd : (frontier s).encard ≤ b)
    (G : Set X) (fg : G.Finite) (bad : ∀ x ∈ frontier s, x ∉ G → Bound x 2) :
    ∃ t : Set X, (∀ x ∈ F, x ∈ s ↔ x ∈ t) ∧ Disjoint (frontier t) F ∧
      (frontier t).encard ≤ b ∧ ∀ x ∈ frontier t, Bound x 2 := by
  induction G, fg using Set.Finite.induction_on generalizing s with
  | empty => exact ⟨s, fun _ _ => Iff.rfl, away, bd, fun x a => bad x a (notMem_empty _)⟩
  | @insert p S _ _ ih =>
    by_cases hp : p ∈ frontier s
    · let O := (F ∪ (frontier s \ {p}))ᶜ
      have op : IsOpen O := (cl.union (finite_of_encard_le_coe bd).sdiff.isClosed).isOpen_compl
      have inside : p ∈ O := fun m => m.elim (disjoint_left.mp away hp) fun t => t.2 rfl
      have sep : frontier s ∩ O ⊆ {p} := fun x a => by
        by_contra ne
        exact a.2 (Or.inr ⟨a.1, ne⟩)
      obtain ⟨v, K, c, i, e, u, ok⟩ := move h p s O op sep
      have rest : ∀ x ∈ frontier v, x ∉ O → x ∈ frontier s \ {p} := fun x m t =>
        ⟨e.outside c (fun n => t (i n)) m, fun y => t ((mem_singleton_iff.mp y).symm ▸ inside)⟩
      have av : Disjoint (frontier v) F := disjoint_left.mpr fun x a f =>
        disjoint_left.mp away (rest x a (fun t => t (Or.inl f))).1 f
      have sub : frontier v ⊆ (frontier s \ {p}) ∪ (frontier v ∩ O) := by
        intro x a
        by_cases k : x ∈ O
        · exact Or.inr ⟨a, k⟩
        · exact Or.inl (rest x a k)
      have bound : (frontier v).encard ≤ b := by
        refine (encard_mono sub).trans ((encard_union_le _ _).trans ?_)
        exact (add_le_add le_rfl (encard_le_one_iff_subsingleton.mpr u)).trans
          ((encard_sdiff_singleton_add_one hp).le.trans bd)
      have restbad : ∀ x ∈ frontier v, x ∉ S → Bound x 2 := by
        intro x a n
        by_cases k : x ∈ O
        · exact ok x ⟨a, k⟩
        have r := rest x a k
        exact bad x r.1 (fun t => (mem_insert_iff.mp t).elim r.2 n)
      obtain ⟨t, f, z⟩ := ih v av bound restbad
      exact ⟨t, fun x g => (e x fun j => (i j) (Or.inl g)).trans (f x g), z⟩
    · exact ih s away bd fun x a n => bad x a fun k =>
        (mem_insert_iff.mp k).elim (fun e => hp (e ▸ a)) n

/-- Keep a closed protected set fixed while replacing a finite frontier. See `lem:tidy`. -/
theorem tidy {X : Type} [MetricSpace X] (h : ∀ p : X, Bound p 3) (s F : Set X)
    (cl : IsClosed F) (away : Disjoint (frontier s) F) {b : ℕ} (bd : (frontier s).encard ≤ b) :
    ∃ t : Set X, (∀ x ∈ F, x ∈ s ↔ x ∈ t) ∧ Disjoint (frontier t) F ∧
      (frontier t).encard ≤ b ∧ ∀ x ∈ frontier t, Bound x 2 := by
  exact clean_ind h s F cl away bd (frontier s) (finite_of_encard_le_coe bd)
    (fun _ m n => (n m).elim)

theorem ordinary_basis (h : ∀ p : X, Bound p 3) (p : X) {b : ℕ} (bp : Bound p b)
    (O : Set X) (o : O ∈ 𝓝 p) :
    ∃ t ∈ 𝓝 p, t ⊆ O ∧ (frontier t).encard ≤ b ∧ ∀ x ∈ frontier t, Bound x 2 := by
  obtain ⟨K, kp, c, i⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.mpr o)
  obtain ⟨s, sp, sk, b⟩ := bp K kp
  let F := {p} ∪ (interior O)ᶜ
  have cl : IsClosed F := isClosed_singleton.union isOpen_interior.isClosed_compl
  have inside : closure s ⊆ interior O := (c.closure_subset_iff.mpr sk).trans i
  have away : Disjoint (frontier s) F := by
    refine disjoint_left.mpr fun x m y => ?_
    rcases y with a | a
    · rw [mem_singleton_iff] at a
      exact m.2 (a.symm ▸ mem_interior_iff_mem_nhds.mpr sp)
    · exact a (inside m.1)
  obtain ⟨t, eq, d, bound, good⟩ := tidy h s F cl away b
  have pf : p ∈ F := Or.inl rfl
  have pt := (eq p pf).mp (mem_of_mem_nhds sp)
  have nh : p ∈ interior t := by
    by_contra ne
    exact disjoint_left.mp d ⟨subset_closure pt, ne⟩ pf
  refine ⟨t, mem_interior_iff_mem_nhds.mp nh, ?_, bound, good⟩
  intro x xt
  by_contra no
  have n : x ∉ interior O := fun u => no (interior_subset u)
  exact n (inside (subset_closure ((eq x (Or.inr n)).mpr xt)))

/-- Every metric space of order at most three has a common set of ordinary exits. See `thm:ordinary`. -/
theorem ordinary (X : Type) [MetricSpace X] (h : ∀ p : X, Bound p 3) : Admits X 3 := by
  refine ⟨{x | Bound x 2}, fun p O o => ?_⟩
  by_cases m : Bound p 2
  · obtain ⟨t, n, i, b, a⟩ := ordinary_basis h p m O o
    exact ⟨t, n, i, fun x k => a x k, b.trans (by norm_num), fun _ => b⟩
  · obtain ⟨t, n, i, b, a⟩ := ordinary_basis h p (h p) O o
    exact ⟨t, n, i, fun x k => a x k, b, fun q => (m q).elim⟩

end PortCurve
