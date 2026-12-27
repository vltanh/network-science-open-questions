module

public import DimerLimit.CanonicalLimit
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

open Finset

namespace DimerLimit

variable {A Γ H : Type*} [DecidableEq A] [AddGroup Γ] [AddGroup H] [DecidableEq H]
    {D : Finset (A × A × Γ)} {b : A × A × Γ → ℝ} {φ : Γ →+ H}
    {G : Edges (A × H)} {y : Finset (A × H) → ℝ} {e f : Finset (A × H)}

def spanEdge (φ : Γ →+ H) (x : H) (p : A × A × Γ) : Finset (A × H) :=
  {(p.1,x),(p.2.1,x + φ p.2.2)}

/-- A periodic graph given by the directed displacements of edges in one
cell. The list D contains both directions of each undirected edge. -/
def Periodic (D : Finset (A × A × Γ)) (b : A × A × Γ → ℝ) (φ : Γ →+ H)
    (G : Edges (A × H)) (y : Finset (A × H) → ℝ) : Prop :=
  Pairs G ∧ (∀ i x u, ({(i,x),u} : Finset (A × H)) ∈ G ↔
    ∃ p ∈ D, p.1 = i ∧ u = (p.2.1,x + φ p.2.2)) ∧
    ∀ p ∈ D, ∀ x, y (spanEdge φ x p) = b p

theorem Periodic.edge (s : Periodic D b φ G y) {p : A × A × Γ} (hp : p ∈ D) (x : H) :
    spanEdge φ x p ∈ G := (s.2.1 _ _ _).mpr ⟨p,hp,rfl,rfl⟩

theorem Periodic.witness (s : Periodic D b φ G y) (he : e ∈ G) :
    ∃ p ∈ D, ∃ x, e = spanEdge φ x p := by
  obtain ⟨⟨i,x⟩,u,_,rfl⟩ := card_eq_two.mp (s.1 e he)
  obtain ⟨p,hp,rfl,rfl⟩ := (s.2.1 _ _ _).mp he
  exact ⟨p,hp,x,rfl⟩

theorem Periodic.degree (s : Periodic D b φ G y) : Degree G #D := by
  rintro ⟨i,x⟩
  have sub : incident G (i,x) ⊆ D.image (spanEdge φ x) := by
    intro d h
    obtain ⟨hd,hv⟩ := mem_filter.mp h
    have ex : ∃ u, d = ({(i,x),u} : Finset (A × H)) := by
      obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp (s.1 d hd)
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨v,rfl⟩
      exact ⟨u,pair_comm _ _⟩
    obtain ⟨u,rfl⟩ := ex
    obtain ⟨p,hp,rfl,rfl⟩ := (s.2.1 _ _ _).mp hd
    exact mem_image.mpr ⟨p,hp,rfl⟩
  have c : #(incident G (i,x)) < 2^#D :=
    lt_of_le_of_lt ((card_le_card sub).trans card_image_le) Nat.lt_two_pow_self
  exact_mod_cast Nat.succ_le_of_lt c

theorem Periodic.box (s : Periodic D b φ G y) : Box G y (∑ p ∈ D, |b p|) := by
  intro d hd
  obtain ⟨p,h,x,rfl⟩ := s.witness hd
  rw [s.2.2 p h x]
  exact single_le_sum (f := fun p => |b p|) (fun p _ => abs_nonneg _) h

def translate (A : Type*) (t : H) : A × H ↪ A × H :=
  ⟨fun v => (v.1,t + v.2), by
    intro u v h
    exact Prod.ext (Prod.mk.inj h).1 (add_left_cancel (Prod.mk.inj h).2)⟩

theorem translate_edge (φ : Γ →+ H) (p : A × A × Γ) (t x : H) :
    (spanEdge φ x p).map (translate A t) = spanEdge φ (t+x) p := by
  simp only [spanEdge,map_insert,map_singleton,add_assoc]
  rfl

noncomputable def types (D : Finset (A × A × Γ)) (φ : Γ →+ H) (e : Finset (A × H)) :
    Finset (↥D) := by
  classical
  exact univ.filter fun p => ∃ x, e = spanEdge φ x p.val

theorem mem_types (p : ↥D) : p ∈ types D φ e ↔ ∃ x, e = spanEdge φ x p.val := by
  classical
  simp [types]

theorem translate_types (D : Finset (A × A × Γ)) (φ : Γ →+ H) (e : Finset (A × H))
    (t : H) : types D φ (e.map (translate A t)) = types D φ e := by
  ext p
  rw [mem_types,mem_types]
  constructor
  · rintro ⟨x,h⟩
    refine ⟨-t+x,map_injective (translate A t) ?_⟩
    rw [translate_edge,add_neg_cancel_left,h]
  · rintro ⟨x,rfl⟩
    exact ⟨t+x,translate_edge φ _ _ _⟩

theorem Periodic.mapEdge (s : Periodic D b φ G y) (t : H) (he : e ∈ G) :
    e.map (DimerLimit.translate A t) ∈ G := by
  obtain ⟨p,h,x,rfl⟩ := s.witness he
  rw [translate_edge]
  exact s.edge h _

theorem Periodic.orbits (s : Periodic D b φ G y) : OrbitClasses G (types D φ) := by
  intro e he f _ eq
  obtain ⟨p,h,x,rfl⟩ := s.witness he
  have hp : (⟨p,h⟩ : ↥D) ∈ types D φ f :=
    eq ▸ ((mem_types _).mpr ⟨x,rfl⟩)
  obtain ⟨z,rfl⟩ := (mem_types _).mp hp
  refine ⟨translate A (z-x),fun _ he => s.mapEdge _ he,
    fun d _ => translate_types D φ d _,?_⟩
  rw [translate_edge,sub_add_cancel]

theorem Periodic.const (s : Periodic D b φ G y) : ConstantOn G (types D φ) y := by
  intro e he f _ eq
  obtain ⟨p,h,x,rfl⟩ := s.witness he
  have hp : (⟨p,h⟩ : ↥D) ∈ types D φ f :=
    eq ▸ ((mem_types _).mpr ⟨x,rfl⟩)
  obtain ⟨z,hz⟩ := (mem_types _).mp hp
  change f = spanEdge φ z p at hz
  rw [hz,s.2.2 _ h x,s.2.2 _ h z]

end DimerLimit
