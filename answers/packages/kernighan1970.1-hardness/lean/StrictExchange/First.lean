module

public import StrictExchange.Cubic

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

-- BEGIN CLAUSE DEFINITIONS
variable {U I : Type} {w : ℕ}

/-- An ordered clause specifies the variable and satisfying value at each position. -/
abbrev Formula (U I : Type) (w : ℕ) := I → Fin w → U × Bool

def TrueAt (φ : Formula U I w) (x : U → Bool) (i : I) (j : Fin w) : Prop :=
  x (φ i j).1 = (φ i j).2

def First (φ : Formula U I w) (x : U → Bool) (i : I) (j : Fin w) : Prop :=
  TrueAt φ x i j ∧ ∀ t, t < j → ¬TrueAt φ x i t

/-- Two positions can occur together as first true literals. -/
def agreement (φ : Formula U I w) : SimpleGraph (I × Fin w) where
  Adj a b := a.1 ≠ b.1 ∧ ∃ x, First φ x a.1 a.2 ∧ First φ x b.1 b.2
  symm := ⟨by rintro a b ⟨e,x,s,t⟩; exact ⟨e.symm,x,t,s⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def positions [Fintype I] (φ : Formula U I w) (x : U → Bool) : Finset (I × Fin w) :=
  univ.filter fun a => First φ x a.1 a.2
-- END CLAUSE DEFINITIONS

variable {φ : Formula U I w} {x : U → Bool} {i : I} {a b : Fin w}

theorem First.unique (p : First φ x i a) (q : First φ x i b) : a = b :=
  le_antisymm (le_of_not_gt fun e => p.2 _ e q.1) (le_of_not_gt fun e => q.2 _ e p.1)

theorem first_of_true (sat : ∃ j, TrueAt φ x i j) : ∃ j, First φ x i j := by
  let s := univ.filter (TrueAt φ x i)
  obtain ⟨j,e⟩ := sat
  have live : s.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _,e⟩⟩
  exact ⟨s.min' live, (mem_filter.mp (s.min'_mem live)).2, fun t lt h =>
    (not_le.mpr lt) (s.min'_le t (mem_filter.mpr ⟨mem_univ _,h⟩))⟩

variable [Fintype I]

theorem mem_positions {p : I × Fin w} :
    p ∈ positions φ x ↔ First φ x p.1 p.2 := by simp [positions]

theorem picks_clique (sat : ∀ i, ∃ j, TrueAt φ x i j) :
    Witness (agreement φ) (Fintype.card I) (positions φ x) := by
  choose j ok using fun i => first_of_true (sat i)
  have eq : positions φ x = univ.image (fun i => (i, j i)) := by
    ext ⟨i,t⟩
    rw [mem_positions,mem_image]
    constructor
    · exact fun e => ⟨i,mem_univ _,Prod.ext rfl ((ok i).unique e)⟩
    · rintro ⟨a,_,h⟩
      cases h
      exact ok _
  constructor
  · rw [eq, card_image_of_injective _ (fun a b e => congrArg Prod.fst e), card_univ]
  rintro ⟨a,b⟩ e ⟨c,d⟩ f ne
  have p : First φ x a b := mem_positions.mp e
  have q : First φ x c d := mem_positions.mp f
  refine ⟨?_, x, p, q⟩
  change a ≠ c
  rintro rfl
  exact ne (Prod.ext rfl (p.unique q))

theorem select_positions {s : Finset (I × Fin w)}
    (c : Witness (agreement φ) (Fintype.card I) s) :
    ∃ r : I → Fin w, ∀ i, (i, r i) ∈ s := by
  let f : ↥s → I := fun p => p.val.1
  have inj : Function.Injective f := by
    intro a b e
    by_contra ne
    exact (c.2 a.val a.property b.val b.property (fun h => ne (Subtype.ext h))).1 e
  have sur := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,(Fintype.card_coe s).trans c.1⟩).2
  choose p hp using sur
  refine ⟨fun i => (p i).val.2, fun i => ?_⟩
  have e : (p i).val.1 = i := hp i
  exact (congrArg (fun a => (a,(p i).val.2)) e) ▸ (p i).property

/-- First true positions encode each satisfying assignment exactly once.
    See `thm:first`. -/
theorem first_bijection (φ : Formula U I w) (many : 2 ≤ Fintype.card I)
    (seen : ∀ v, ∃ i, ∀ j, (φ i j).1 = v) :
    Set.BijOn (positions φ) {x | ∀ i, ∃ j, TrueAt φ x i j}
      {s | Witness (agreement φ) (Fintype.card I) s} := by
  refine ⟨fun _ h => picks_clique h, ?_, ?_⟩
  · intro x hx y _ eq
    funext v
    obtain ⟨i,read⟩ := seen v
    obtain ⟨j,e⟩ := first_of_true (hx i)
    have mem : (i,j) ∈ positions φ y := eq ▸ (mem_positions.mpr e : (i,j) ∈ positions φ x)
    have a : x (φ i j).1 = (φ i j).2 := e.1
    have b : y (φ i j).1 = (φ i j).2 := (mem_positions.mp mem).1
    rw [read] at a b
    exact a.trans b.symm
  intro s hs
  change Witness (agreement φ) (Fintype.card I) s at hs
  obtain ⟨r,mem⟩ := select_positions hs
  have pair (i j : I) (ne : i ≠ j) :
      ∃ x, First φ x i (r i) ∧ First φ x j (r j) :=
    (hs.2 _ (mem i) _ (mem j) (fun h => ne (congrArg Prod.fst h))).2
  have joint (i j : I) : ∃ x, First φ x i (r i) ∧ First φ x j (r j) := by
    by_cases e : i = j
    · subst j
      have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp many
      obtain ⟨u,ne⟩ := exists_ne i
      obtain ⟨x,h,_⟩ := pair i u ne.symm
      exact ⟨x,h,h⟩
    exact pair i j e
  choose read hread using seen
  let x (v : U) := (φ (read v) (r (read v))).2
  have localValue (i : I) (t : Fin w) :
      ∃ y, First φ y i (r i) ∧ x (φ i t).1 = y (φ i t).1 := by
    let v := (φ i t).1
    obtain ⟨y,a,b⟩ := joint i (read v)
    have h : y (φ (read v) (r (read v))).1 = x v := b.1
    rw [hread] at h
    exact ⟨y,a,h.symm⟩
  have chosen (i : I) : First φ x i (r i) := by
    constructor
    · obtain ⟨y,h,e⟩ := localValue i (r i)
      exact e.trans h.1
    intro t lt yes
    obtain ⟨y,h,e⟩ := localValue i t
    exact h.2 t lt (e.symm.trans yes)
  have sat : ∀ i, ∃ j, TrueAt φ x i j := fun i => ⟨r i,(chosen i).1⟩
  refine ⟨x,sat,eq_of_subset_of_card_le ?_ (le_of_eq (hs.1.trans (picks_clique sat).1.symm))⟩
  rintro ⟨i,t⟩ ht
  have h : First φ x i t := mem_positions.mp ht
  rw [h.unique (chosen i)]
  exact mem i

end StrictExchange
end
