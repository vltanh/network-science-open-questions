module

public import ComponentRange.Packing

public section

namespace ComponentRange

open Finset
variable {V : Type*} [DecidableEq V] {d : V → ℕ} {S A B : Finset V}
  {E F : List (V × V)} {x y : V}

@[simp] theorem degree_cons {a : V} : degree ((x,y)::E) a =
    (if x = a then 1 else 0) + (if y = a then 1 else 0) + degree E a := by
  simp [degree]

@[simp] theorem degree_append : degree (E ++ F) x = degree E x + degree F x := by
  simp [degree]

theorem outside (w : Within E S) (hx : x ∉ S) : degree E x = 0 := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨x',y'⟩ := e
    obtain ⟨h,k,_⟩ := w (x',y') (by simp)
    have a : x' ≠ x := fun e ↦ hx (e ▸ h)
    have b : y' ≠ x := fun e ↦ hx (e ▸ k)
    simp [a,b,ih (fun e he ↦ w e (List.mem_cons_of_mem _ he))]

theorem mass (w : Within E S) : (∑ v ∈ S, degree E v) = 2*E.length := by
  induction E with
  | nil => simp [degree]
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨hx,hy,_⟩ := w (x,y) (by simp)
    change x ∈ S at hx
    change y ∈ S at hy
    have h := ih (fun e he ↦ w e (List.mem_cons_of_mem _ he))
    simp [sum_add_distrib,hx,hy,h,Nat.mul_add,add_comm]

theorem upper (w : Within E S) : degree E x ≤ E.length := by
  induction E with
  | nil => exact le_rfl
  | cons e E ih =>
    obtain ⟨u,v⟩ := e
    have ne : u ≠ v := (w (u,v) (by simp)).2.2
    have := ih (fun e he ↦ w e (List.mem_cons_of_mem _ he))
    rw [degree_cons,List.length_cons]
    split_ifs <;> first | omega | grind

omit [DecidableEq V] in
theorem Within.closed (w : Within E S) : Closed E S :=
  fun e he ↦ iff_of_true (w e he).1 (w e he).2.1

/-- The distinct edges with both endpoints in A, using their stored order. -/
def internal (E : List (V × V)) (A : Finset V) : Finset (V × V) :=
  E.toFinset.filter fun e ↦ e.1 ∈ A ∧ e.2 ∈ A

private theorem more (h : A ⊆ B) (he : (x,y) ∈ E) (u : x ∈ B) (v : y ∈ B)
    (missing : ¬(x ∈ A ∧ y ∈ A)) : (internal E A).card < (internal E B).card := by
  apply card_lt_card
  constructor
  · intro e he'
    obtain ⟨i,j,k⟩ := mem_filter.mp he'
    exact mem_filter.mpr ⟨i,h j,h k⟩
  · intro hl
    have hs : (x,y) ∈ internal E B := mem_filter.mpr ⟨List.mem_toFinset.mpr he,u,v⟩
    exact missing (mem_filter.mp (hl hs)).2

theorem Component.size (w : Within E S) (c : Component E S) : S.card ≤ E.length + 1 := by
  let sets := S.powerset.filter fun A ↦ A.Nonempty ∧ A.card ≤ (internal E A).card + 1
  obtain ⟨x,hx⟩ := c.1
  have mem : {x} ∈ sets := by simp [sets,hx]
  obtain ⟨A,ha,maxA⟩ := exists_max_image sets card ⟨_,mem⟩
  obtain ⟨su,ne,small⟩ := mem_filter.mp ha
  have sub := mem_powerset.mp su
  have all : ∀ z ∈ S, (internal E A).card < (internal E (insert z A)).card → z ∈ A := by
    intro z hz hi
    by_contra out
    have sz := card_insert_of_notMem out
    have mem' : insert z A ∈ sets :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hz sub),insert_nonempty ..,by omega⟩
    have := maxA _ mem'
    omega
  have cl : Closed E A := by
    rintro ⟨u,v⟩ he
    obtain ⟨hu,hv,_⟩ := w _ he
    constructor
    · intro a
      by_contra b
      exact b (all v hv (more (subset_insert ..) he (mem_insert_of_mem a)
        (mem_insert_self ..) (fun p ↦ b p.2)))
    · intro b
      by_contra a
      exact a (all u hu (more (subset_insert ..) he (mem_insert_self ..)
        (mem_insert_of_mem b) (fun p ↦ a p.1)))
  replace small := (c.2.2 A sub ne cl) ▸ small
  have h : (internal E S).card ≤ E.length :=
    (card_filter_le _ _).trans (List.toFinset_card_le _)
  omega

theorem necessary (pos : ∀ x ∈ S, 0 < d x) (r : Realizes d S E) (c : Component E S) :
    Full d S := by
  have sum : (∑ x ∈ S, d x) = 2 * E.length := (sum_congr rfl r.2).symm.trans (mass r.1)
  have eq : edges d S = E.length := by unfold edges; omega
  refine ⟨make_balanced c.1 pos sum ?_, by rw [eq]; exact c.size r.1⟩
  intro x hx
  rw [←r.2 x hx]
  exact upper r.1

end ComponentRange
