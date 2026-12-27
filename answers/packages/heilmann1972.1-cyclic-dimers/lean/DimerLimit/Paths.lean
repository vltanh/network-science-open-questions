module

public import DimerLimit.Delete

@[expose] public section

open Finset

namespace DimerLimit

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {S : Finset V} {b : Finset V → ℝ}
    {u v z : V} {e : Finset V}

def Next (H : Edges V) (x y : V) : Prop := x = y ∨ ∃ e ∈ H, x ∈ e ∧ y ∈ e

def Reaches (H : Edges V) (n : ℕ) (x y : V) : Prop :=
  ∃ f : ℕ → V, f 0 = x ∧ f n = y ∧ ∀ i, i < n → Next H (f i) (f (i+1))

section
omit [DecidableEq V]
variable {n : ℕ}

theorem Next.symm (h : Next G u v) : Next G v u := by
  rcases h with rfl|⟨e,he,a,c⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨e,he,c,a⟩

theorem reaches_refl (G : Edges V) (n : ℕ) (x : V) : Reaches G n x x :=
  ⟨fun _ => x,rfl,rfl,fun _ _ => Or.inl rfl⟩

theorem Reaches.append (h : Reaches G n u v) (s : Next G v z) : Reaches G (n+1) u z := by
  obtain ⟨f,a,c,d⟩ := h
  refine ⟨fun i => if i ≤ n then f i else z,by simpa,by simp,?_⟩
  intro i hi
  simp only [ite_eq_left (show i ≤ n by omega)]
  split
  · exact d i (by omega)
  · have eq : i = n := by omega
    rw [eq,c]
    exact s

theorem Reaches.prepend (h : Reaches G n u v) (s : Next G z u) : Reaches G (n+1) z v := by
  obtain ⟨f,a,c,d⟩ := h
  refine ⟨fun i => if i = 0 then z else f (i-1),by simp,by simpa,?_⟩
  rintro (_|i) hi
  · simpa [a] using s
  exact d i (Nat.lt_of_succ_lt_succ hi)

theorem Reaches.grow (reach : ∀ a ∈ S, ∀ c ∈ S, Reaches G n a c)
    (hv : v ∈ S) (s : Next G v z) [DecidableEq V] :
    ∀ a ∈ insert z S, ∀ c ∈ insert z S, Reaches G (n+1) a c := by
  intro a ha c hc
  rcases mem_insert.mp ha with rfl|a' <;> rcases mem_insert.mp hc with rfl|c'
  · exact reaches_refl _ _ _
  · exact (reach _ hv _ c').prepend s.symm
  · exact (reach _ a' _ hv).append s
  · exact (reach _ a' _ c').append (Or.inl rfl)
end

theorem grow_set (he : e ∈ G) (c : #e = 2) {R : ℕ} (large : 2 ≤ R) :
    ∃ S : Finset V, 2 ≤ #S ∧ #S ≤ R ∧ (#S = R ∨ Closed G S) ∧
      ∀ x ∈ S, ∀ y ∈ S, Reaches G (#S) x y := by
  classical
  let ok (S : Finset V) := 2 ≤ #S ∧ #S ≤ R ∧ ∀ x ∈ S, ∀ y ∈ S, Reaches G (#S) x y
  let F := (covered G).powerset.filter ok
  have mem (S) : S ∈ F ↔ S ⊆ covered G ∧ ok S := by simp [F]
  have init : e ∈ F := by
    refine (mem _).mpr ⟨fun x hx => mem_biUnion.mpr ⟨e,he,hx⟩,c.ge,c.le.trans large,?_⟩
    intro x hx y hy
    rw [c]
    exact (reaches_refl _ 1 x).append (Or.inr ⟨e,he,hx,hy⟩)
  obtain ⟨S,h,m⟩ := exists_max_image F card ⟨_,init⟩
  obtain ⟨sub,a,d,r⟩ := (mem _).mp h
  refine ⟨S,a,d,or_iff_not_imp_left.mpr ?_,r⟩
  intro small f hf v hv vs z hz
  by_contra no
  have le : #(insert z S) ≤ #S := by
    apply m
    apply (mem _).mpr
    refine ⟨insert_subset (mem_biUnion.mpr ⟨f,hf,hz⟩) sub,?_⟩
    unfold ok
    rw [card_insert_of_notMem no]
    exact ⟨by omega,by omega,Reaches.grow r vs (Or.inr ⟨f,hf,hv,hz⟩)⟩
  rw [card_insert_of_notMem no] at le
  omega
end DimerLimit
