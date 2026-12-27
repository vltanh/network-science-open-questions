module

public import Arms.Chambers

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Arms


variable {X : Type} [TopologicalSpace X] {p : X} {E F L R : Set X} {m : ℕ}
  {T : Finset X}

def pattern (G : Fin m → Set X) (s : Finset (Fin m)) := ⋃ i ∈ s, G i

theorem trace_patterns (sub : F ⊆ E) {G : Fin m → Set X}
    (c : ∀ i, IsPreconnected (G i)) (e : F = ⋃ i, G i)
    (l : IsClosed L) (r : IsClosed R) (cov : L ∪ R = E)
    (d : Disjoint F (L ∩ R)) : ∃ s, pattern G s = F ∩ L := by
  refine ⟨Finset.univ.filter (fun i => G i ⊆ L), ?_⟩
  ext x
  simp only [pattern, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_inter_iff]
  constructor
  · rintro ⟨i, t, m⟩
    exact ⟨e.symm ▸ subset_iUnion G i m, t m⟩
  · rintro ⟨xf, xl⟩
    obtain ⟨i, xg⟩ := mem_iUnion.mp (e ▸ xf)
    have u : G i ⊆ F := by rw [e]; exact subset_iUnion _ _
    have v : G i ⊆ L ∪ R := by rw [cov]; exact u.trans sub
    have alt := isPreconnected_iff_subset_of_disjoint_closed.mp (c i) L R l r v
      (disjoint_iff_inter_eq_empty.mp (d.mono_left u))
    exact ⟨i, alt.resolve_right fun t => disjoint_left.mp d xf ⟨xl, t xg⟩, xg⟩

theorem replacement (e : E ∈ 𝓝 p) (F L₀ R₀ : Set X) :
    ∃ D ∈ 𝓝 p, ∀ (T : Finset X) (L R : Set X), Split p E T L R →
      F ∩ L = L₀ → F ∩ R = R₀ →
      ∃ (S : Finset X) (A B : Set X), S.card ≤ T.card ∧ Split p E S A B ∧
        F ∩ A = L₀ ∧ F ∩ B = R₀ ∧ D ⊆ A ∧ Disjoint D B := by
  let fits (k : ℕ) := ∃ (S : Finset X) (A B : Set X), S.card = k ∧ Split p E S A B ∧
    F ∩ A = L₀ ∧ F ∩ B = R₀
  by_cases ex : ∃ k, fits k
  · obtain ⟨S, A, B, cs, cut, h, j⟩ := Nat.find_spec ex
    have d : E \ B ∈ 𝓝 p := Filter.inter_mem e (cut.right.isOpen_compl.mem_nhds cut.away)
    refine ⟨E \ B, d, fun T L R c v w =>
      ⟨S, A, B, cs.trans_le (Nat.find_min' ex ⟨T, L, R, rfl, c, v, w⟩), cut, h, j, ?_,
        disjoint_left.mpr fun _ x => x.2⟩⟩
    exact fun x hx => (show x ∈ A ∪ B from cut.cover.symm ▸ hx.1).resolve_right hx.2
  · exact ⟨E, e, fun T L R c v w => (ex ⟨T.card, T, L, R, rfl, c, v, w⟩).elim⟩

/-- Store cuts with all possible traces on the interface and a common neighborhood of the root. See `lem:reserve`. -/
theorem reserve {X : Type} [TopologicalSpace X] {p : X} {E F : Set X}
    (n : ℕ) (e : E ∈ 𝓝 p) (sub : F ⊆ E) {m : ℕ} (f : Few F m) :
    ∃ D ∈ 𝓝 p, Reserved p n E F D := by
  obtain ⟨G, c, eq⟩ := f
  have one := fun s : Finset (Fin m) × Finset (Fin m) =>
    replacement e F (pattern G s.1) (pattern G s.2)
  choose D d h using one
  refine ⟨⋂ s, D s, Filter.iInter_mem.mpr d, ?_⟩
  intro T _ sep L R cut
  have v : Disjoint F (L ∩ R) := by rw [cut.overlap]; exact sep
  obtain ⟨s, es⟩ := trace_patterns sub c eq cut.left cut.right cut.cover v
  obtain ⟨t, et⟩ := trace_patterns sub c eq cut.right cut.left
    ((union_comm _ _).trans cut.cover) (by rwa [inter_comm R L])
  obtain ⟨S, A, B, k, b, l, r, u, g⟩ := h (s, t) T L R cut es.symm et.symm
  have inc := iInter_subset D (s, t)
  exact ⟨S, A, B, k, b, l.trans es, r.trans et, inc.trans u, g.mono_left inc⟩

end Arms
