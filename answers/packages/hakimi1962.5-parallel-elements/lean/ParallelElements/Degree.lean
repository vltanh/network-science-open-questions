module

public import ParallelElements.Defs

public section

namespace ParallelElements

open Finset
variable {V : Type*} [DecidableEq V] {d : V → ℕ} {S A B : Finset V}
  {g f : Net V} {x y : V} {b p k m : ℕ}

omit [DecidableEq V] in
theorem mass_mono (le : ∀ x ∈ S, ∀ y ∈ S, f x y ≤ g x y) :
    mass S f ≤ mass S g :=
  sum_le_sum fun x hx ↦ sum_le_sum (le x hx)

omit [DecidableEq V] in
theorem mass_congr (eq : ∀ x ∈ S, ∀ y ∈ S, f x y = g x y) :
    mass S f = mass S g :=
  sum_congr rfl fun x hx ↦ sum_congr rfl (eq x hx)

omit [DecidableEq V] in
theorem counts (h : Realizes d S g) :
    singles S g + parallels S g = ∑ x ∈ S, d x := by
  unfold singles parallels mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [← h.2 x hx,← sum_add_distrib]
  refine sum_congr rfl fun y hy ↦ ?_
  simp only
  split_ifs <;> omega

theorem Legal.even (gok : Legal S g) : ∃ k, mass S g = 2*k := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp [mass]⟩
  | @insert x A n ih =>
    obtain ⟨k,e⟩ := ih (fun v hv ↦ by
      obtain ⟨z,r⟩ := gok v (mem_insert_of_mem hv)
      exact ⟨z,fun y hy ↦ r y (mem_insert_of_mem hy)⟩)
    obtain ⟨z,r⟩ := gok x (mem_insert_self _ _)
    have t : (∑ y ∈ A, g y x) = ∑ y ∈ A, g x y :=
      sum_congr rfl fun y hy ↦ (r _ (mem_insert_of_mem hy)).symm
    refine ⟨k + ∑ y ∈ A, g x y,?_⟩
    unfold mass at *
    simp only [sum_insert n,sum_add_distrib,z,e,t]
    omega

theorem Legal.layer (gok : Legal S g) :
    ∃ k, Layer (fun v ↦ ∑ y ∈ S, g v y) S k := by
  obtain ⟨k,e⟩ := gok.even
  refine ⟨k,e,?_⟩
  intro x hx
  obtain ⟨z,r⟩ := gok x hx
  have rest : (∑ y ∈ S.erase x, g x y) ≤
      ∑ v ∈ S.erase x, ∑ y ∈ S, g v y := by
    refine sum_le_sum fun v hv ↦ ?_
    rw [r v (mem_of_mem_erase hv)]
    exact single_le_sum (fun _ _ ↦ Nat.zero_le _) hx
  have a := sum_erase_add S (g x) hx
  have t := sum_erase_add S (fun v ↦ ∑ y ∈ S, g v y) hx
  unfold mass at e
  simp only
  omega

@[expose] def link (x y : V) (t : ℕ) : Net V := fun v w ↦
  if x = v ∧ y = w ∨ y = v ∧ x = w then t else 0

theorem link_legal (ne : x ≠ y) (S : Finset V) (t : ℕ) : Legal S (link x y t) := by
  intro v hv
  unfold link
  constructor
  · split <;> grind
  · intro w hw
    split_ifs <;> grind

theorem link_row {t : ℕ} (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (v : V) :
    (∑ w ∈ S, link x y t v w) =
      (if x = v then t else 0) + (if y = v then t else 0) := by
  by_cases a : x = v
  · subst v
    simp [link,Ne.symm ne,hy]
  by_cases b : y = v
  · subst v
    simp [link,ne,hx]
  simp [link,a,b]

omit [DecidableEq V] in
theorem Legal.add (a : Legal S f) (b : Legal S g) : Legal S (fun x y ↦ f x y + g x y) :=
  fun v hv ↦ ⟨by simp only [(a v hv).1,(b v hv).1,Nat.add_zero],fun w hw ↦
    by simp only [(a v hv).2 w hw,(b v hv).2 w hw]⟩

theorem Realizes.extend {r : V → ℕ} {t : ℕ} (h : Realizes r S g) (hx : x ∈ S)
    (hy : y ∈ S) (ne : x ≠ y)
    (eq : ∀ v ∈ S, d v = r v + ((if x = v then t else 0) + (if y = v then t else 0))) :
    Realizes d S (fun v w ↦ g v w + link x y t v w) := by
  refine ⟨h.1.add (link_legal ne S t),?_⟩
  intro v hv
  rw [sum_add_distrib,h.2 v hv,link_row hx hy ne,eq v hv]


@[expose] def trim (d : V → ℕ) (x y : V) (t : ℕ) : V → ℕ := fun v ↦
  d v - ((if x = v then t else 0) + (if y = v then t else 0))

omit [DecidableEq V] in
theorem Layer.trivial (a : Layer d S 0) : ∀ x ∈ S, d x = 0 :=
  fun _ hx ↦ Nat.eq_zero_of_le_zero (a.2 _ hx)

theorem Layer.reduce {t : ℕ} (h : Layer d S m) (hx : x ∈ S) (hy : y ∈ S)
    (ne : x ≠ y) (sx : t ≤ d x) (sy : t ≤ d y)
    (others : ∀ z ∈ S, z ≠ x → z ≠ y → d z + t ≤ m) :
    Layer (trim d x y t) S (m-t) ∧
    ∀ v ∈ S, d v = trim d x y t v +
      ((if x = v then t else 0) + (if y = v then t else 0)) := by
  have eq (v) (_ : v ∈ S) : d v = trim d x y t v +
      ((if x = v then t else 0) + (if y = v then t else 0)) := by
    unfold trim
    split_ifs <;> first | omega | grind
  refine ⟨⟨?_,?_⟩,eq⟩
  · have q : (∑ v ∈ S, d v) = ∑ v ∈ S, (trim d x y t v +
        ((if x = v then t else 0) + (if y = v then t else 0))) := sum_congr rfl eq
    rw [h.1] at q
    simp only [sum_add_distrib,sum_ite_eq,ite_eq_left hx,ite_eq_left hy] at q
    omega
  · intro v hv
    have b := h.2 v hv
    have c := eq v hv
    by_cases a : x = v
    · rw [ite_eq_left a] at c
      omega
    by_cases e : y = v
    · rw [ite_eq_left e] at c
      omega
    have := others v hv (Ne.symm a) (Ne.symm e)
    omega

theorem Layer.realizable (h : Layer d S m) : ∃ g, Realizes d S g := by
  induction m generalizing d with
  | zero => exact ⟨fun _ _ ↦ 0,by simp [Realizes,Legal]; exact fun _ hx ↦ (h.trivial _ hx).symm⟩
  | succ m ih =>
    have s := h.1
    have n : S.Nonempty := by
      by_contra! z
      simp [z] at s
    obtain ⟨x,hx,lx⟩ := S.exists_max_image d n
    have mx := h.2 x hx
    have a := sum_erase_add S d hx
    have nz : (S.erase x).Nonempty := by
      by_contra! z
      rw [z,sum_empty] at a
      omega
    obtain ⟨y,hy,ly⟩ := (S.erase x).exists_max_image d nz
    obtain ⟨ne,ys⟩ := mem_erase.mp hy
    have y1 : 1 ≤ d y := by
      by_contra e
      have z := sum_eq_zero (s := S.erase x) (f := d)
        (fun v hv ↦ by have := ly v hv; omega)
      omega
    obtain ⟨t,eq⟩ := h.reduce hx ys (Ne.symm ne) (y1.trans (lx y ys)) y1 (by
      intro z hz zx zy
      have b := sum_erase_add (S.erase x) d hy
      have u := mem_erase.mpr ⟨zx,hz⟩
      have c := single_le_sum (f := d) (fun _ _ ↦ Nat.zero_le _)
        (mem_erase.mpr ⟨zy,u⟩)
      have := lx z hz
      have := ly z u
      omega)
    obtain ⟨g,r⟩ := ih t
    exact ⟨_,r.extend hx ys (Ne.symm ne) eq⟩

end ParallelElements
