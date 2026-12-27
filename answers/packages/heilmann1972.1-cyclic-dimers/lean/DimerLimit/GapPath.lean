module

public import DimerLimit.Defects

@[expose] public section

open Finset

namespace DimerLimit.Gap

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {S C : Finset V} {b : Finset V → ℝ}
    {u v w x y z : V} {e f : Finset V}

def isolated (S : Finset V) (u : V) (N : Edges V) : Prop :=
  free N u ∧ ∀ w ∈ S.erase u, ¬ free (inside N S) w

def crossing (G : Edges V) (S : Finset V) (y : V) :=
  (incident G y).filter fun e => ¬ e ⊆ S

theorem mem_crossing : e ∈ crossing G S y ↔ e ∈ G ∧ y ∈ e ∧ ¬ e ⊆ S := by
  simp [crossing,incident,and_assoc]

def mask (S : Finset V) (u : V) (M : Edges V) := M.filter (Disjoint · (S.erase u))

theorem mem_mask : e ∈ mask S u M ↔ e ∈ M ∧ Disjoint e (S.erase u) := mem_filter

theorem mask_sub : mask S u M ⊆ M := filter_subset _ _

noncomputable def zone (S : Finset V) (u : V) (G : Edges V) :=
  patch (mask S u G) u \ S.erase u

theorem pivot (g : Pairs G) (S : Finset V) (u : V) : u ∈ zone S u G :=
  mem_sdiff.mpr ⟨(patch_spec (g.subset mask_sub) u).1,notMem_erase _ _⟩

theorem outside (h : x ∈ zone S u G) : x ∉ S.erase u := (mem_sdiff.mp h).2

theorem stops (g : Pairs G) : Closed (mask S u G) (zone S u G) := by
  intro e he x hx hz y hy
  have cl := (patch_spec (g.subset (mask_sub (S := S) (u := u))) u).2.1
  exact mem_sdiff.mpr ⟨cl _ he _ hx (mem_sdiff.mp hz).1 hy,
    disjoint_left.mp (mem_mask.mp he).2 hy⟩

theorem isolated_stays (hn : N ∈ ensemble G) (iso : isolated S u N)
    (he : e ∈ N) (hx : x ∈ e) (hz : x ∈ zone S u (M ∪ N)) :
    Disjoint e (S.erase u) := by
  apply disjoint_left.mpr
  intro y ye ys
  have eS : e ⊆ S := by
    by_contra no
    apply iso.2 y ys
    intro f hf yf
    have eq := (mem_ensemble.mp hn).2 e he f (mem_inside.mp hf).1 _ ye yf
    exact no (eq.symm ▸ (mem_inside.mp hf).2)
  have ne : x ≠ u := fun eq => iso.1 _ he (eq ▸ hx)
  exact outside hz (mem_erase.mpr ⟨ne,eS hx⟩)

def Returns (S : Finset V) (u : V) (M N : Edges V) (e : Finset V) : Prop :=
  e ∈ M ∧ ¬ Disjoint e (S.erase u) ∧ ∃ x ∈ e, x ∈ zone S u (M ∪ N)

theorem Returns.cross (r : Returns S u M N e) (hm : M ∈ ensemble G) (h : free (inside M S) u) :
    ∃ y ∈ S.erase u, e ∈ crossing G S y := by
  obtain ⟨he,d,x,xe,xz⟩ := r
  obtain ⟨y,ye,ys⟩ := not_disjoint_iff.mp d
  refine ⟨y,ys,mem_crossing.mpr ⟨(mem_ensemble.mp hm).1 he,ye,?_⟩⟩
  intro inS
  have ne : x ≠ u := fun eq => h _ (mem_inside.mpr ⟨he,inS⟩) (eq ▸ xe)
  exact outside xz (mem_erase.mpr ⟨ne,inS xe⟩)

theorem masked_free (hm : Matching M) (he : e ∈ M)
    (d : ¬ Disjoint e (S.erase u)) (xe : x ∈ e) : free (mask S u M) x := by
  intro f hf xf
  have eq := hm _ he _ (mem_mask.mp hf).1 _ xe xf
  exact d (eq.symm ▸ (mem_mask.mp hf).2)

theorem Returns.unique (r : Returns S u M N e) (r' : Returns S u M N f)
    (g : Pairs G) (hm : M ∈ ensemble G) (hn : N ∈ ensemble G) (iso : isolated S u N) : e = f := by
  obtain ⟨he,d,x,xe,xz⟩ := r
  obtain ⟨hf,d',y,yf,yz⟩ := r'
  obtain ⟨m,p⟩ := mem_ensemble.mp hm
  obtain ⟨n,q⟩ := mem_ensemble.mp hn
  by_cases eq : x = y
  · exact p _ he _ hf x xe (eq.symm ▸ yf)
  have a := masked_free p he d xe
  have b := masked_free p hf d' yf
  have c : free (mask S u N) u := free_subset iso.1 mask_sub
  have esc := escape (p.subset mask_sub) (q.subset mask_sub)
    ((g.subset m).subset mask_sub) ((g.subset n).subset mask_sub) a b c eq
  have w : mask S u (M ∪ N) = mask S u M ∪ mask S u N := filter_union _ _ _
  have r := (mem_sdiff.mp xz).1
  have r' := (mem_sdiff.mp yz).1
  rw [w] at r r'
  exact (esc.elim (fun j => j r) (fun j => j r')).elim

theorem stop_or_erase (g : Pairs G) (hm : M ∈ ensemble G) (hn : N ∈ ensemble G)
    (h : free (inside M S) u) (iso : isolated S u N) :
    Closed (M ∪ N) (zone S u (M ∪ N)) ∨
    ∃ y ∈ S.erase u, ∃ e ∈ crossing G S y, e ∈ M ∧
      Closed (M.erase e ∪ N) (zone S u (M.erase e ∪ N)) := by
  have p := edges_union (g.subset (mem_ensemble.mp hm).1) (g.subset (mem_ensemble.mp hn).1)
  have touch (f : Finset V) (hf : f ∈ M ∪ N) (x) (hx : x ∈ f)
      (hz : x ∈ zone S u (M ∪ N)) : f ⊆ zone S u (M ∪ N) ∨ Returns S u M N f := by
    by_cases d : Disjoint f (S.erase u)
    · exact Or.inl (stops p _ (mem_mask.mpr ⟨hf,d⟩) _ hx hz)
    have a := (mem_union.mp hf).resolve_right fun h' => d (isolated_stays hn iso h' hx hz)
    exact Or.inr ⟨a,d,x,hx,hz⟩
  by_cases ex : ∃ e, Returns S u M N e
  · right
    obtain ⟨e,r⟩ := ex
    obtain ⟨y,ys,cr⟩ := r.cross hm h
    have same : mask S u (M.erase e ∪ N) = mask S u (M ∪ N) := by
      ext f
      simp only [mem_mask,mem_union,mem_erase]
      by_cases eq : f = e
      · subst f
        simp [r.2.1]
      · simp [eq]
    refine ⟨y,ys,e,cr,r.1,?_⟩
    unfold zone
    rw [same]
    intro f hf x hx hz
    rcases mem_union.mp hf with a|a
    · obtain ⟨ne,em⟩ := mem_erase.mp a
      exact (touch f (mem_union_left _ em) x hx hz).resolve_right
        (fun j => ne (j.unique r g hm hn iso))
    · exact stops p f (mem_mask.mpr ⟨mem_union_right _ a,isolated_stays hn iso a hx hz⟩) x hx hz
  · left
    exact fun f hf x hx hz => (touch f hf x hx hz).resolve_right (fun j => ex ⟨f,j⟩)

end DimerLimit.Gap
