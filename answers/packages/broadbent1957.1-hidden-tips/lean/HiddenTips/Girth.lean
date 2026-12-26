module

public import HiddenTips.Defs

public section

open SimpleGraph

namespace HiddenTips

variable {V : Type*} {G : SimpleGraph V} {x y z : V} {n k : ℕ}

private theorem geodesic (hg : LongCycles G n) (hk : k ≤ n)
    {p : G.Walk x y} (hp : p.IsPath) (hlen : p.length = k) : G.dist x y = k := by
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  by_contra h
  have hne : p ≠ q := by rintro rfl; omega
  obtain ⟨w, _, _, c, hc, hlen'⟩ := hp.exists_isCycle_length_le_add_of_ne
    (q.isPath_of_length_eq_dist hq) hne
  have := hg w c hc
  have := dist_le p
  omega

private theorem same_path {p : G.Walk x y} {q : G.Walk x z}
    (hp : p.IsPath) (hq : q.IsPath) (he : p.edges.Perm q.edges) :
    (⟨y,p⟩ : Σ t, G.Walk x t) = ⟨z,q⟩ := by
  induction p generalizing z with
  | nil =>
    cases q with
    | nil => rfl
    | cons e q => simp at he
  | @cons x u y a p ih =>
    cases q with
    | nil => simp at he
    | @cons _ v z b q =>
      have huv : u = v := by
        have ht := hq.eq_snd_of_mem_edges (w := u) (he.mem_iff.mp (by simp))
        simpa using ht
      subst v
      have h := ih hp.of_cons hq.of_cons (List.Perm.cons_inv he)
      obtain ⟨rfl, heq⟩ := Sigma.mk.inj h
      cases eq_of_heq heq
      rfl

/-- Edge sets of size k reaching distance k correspond exactly to paths
of length k when all cycles have length at least 2n and k ≤ n. -/
theorem leading (hg : LongCycles G n) (x : V) (hk : k ≤ n) :
    Nonempty (Paths G x k ≃ Good G x k) := by
  classical
  let send : Paths G x k → Good G x k := fun t ↦
    ⟨t.val.2.edges.toFinset, by
      rw [List.toFinset_card_of_nodup t.property.1.isTrail.edges_nodup,
        Walk.length_edges, t.property.2],
     t.val.1, geodesic hg hk t.property.1 t.property.2, t.val.2,
     fun _ he ↦ List.mem_toFinset.mpr he⟩
  refine ⟨Equiv.ofBijective send ⟨?_,?_⟩⟩
  · intro p q h
    have he : p.val.2.edges.toFinset = q.val.2.edges.toFinset :=
      congrArg (fun t : Good G x k ↦ t.val) h
    apply Subtype.ext
    apply same_path p.property.1 q.property.1
    rw [List.perm_ext_iff_of_nodup p.property.1.isTrail.edges_nodup
      q.property.1.isTrail.edges_nodup]
    intro e
    rw [← List.mem_toFinset, he, List.mem_toFinset]
  · rintro ⟨E, hc, y, hy, p, hp⟩
    have hs : p.bypass.edges.toFinset ⊆ E := fun _ he ↦
      hp _ (p.edges_bypass_subset_edges (List.mem_toFinset.mp he))
    have ht := p.bypass_isPath
    have hcard : p.bypass.edges.toFinset.card = p.bypass.length := by
      rw [List.toFinset_card_of_nodup ht.isTrail.edges_nodup, Walk.length_edges]
    have hge := dist_le p.bypass
    have hle := Finset.card_le_card hs
    have he : p.bypass.edges.toFinset = E := Finset.eq_of_subset_of_card_le hs (by omega)
    exact ⟨⟨⟨y,p.bypass⟩, ht, by simp only; omega⟩, Subtype.ext he⟩

end HiddenTips
