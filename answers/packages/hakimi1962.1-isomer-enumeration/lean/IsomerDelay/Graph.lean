module

public import IsomerDelay.Defs

public section

open Finset

namespace IsomerDelay

variable {V : Type*} {X Y Z F R S : Graph V} {a b c d : V}

theorem Valid.zero : Valid (0 : Graph V) := ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem Valid.add (h : Valid X) (h' : Valid Y) : Valid (X + Y) :=
  ⟨fun i j => by simp only [Pi.add_apply, h.symm i j, h'.symm i j],
   fun i => by simp [h.diag, h'.diag]⟩

theorem Valid.sub (h : Valid X) (h' : Valid Y) : Valid (X - Y) :=
  ⟨fun i j => by simp only [Pi.sub_apply, h.symm i j, h'.symm i j],
   fun i => by simp [h.diag]⟩

theorem Valid.inf (h : Valid X) (h' : Valid Y) : Valid (X ⊓ Y) :=
  ⟨fun i j => by simp only [Pi.inf_apply, h.symm i j, h'.symm i j],
   fun i => by simp [h.diag]⟩

theorem Valid.scale (h : Valid X) (t : ℕ) : Valid (t • X) :=
  ⟨fun i j => by simp only [Pi.smul_apply, h.symm i j],
   fun i => by simp [h.diag]⟩

theorem Valid.ne (h : Valid X) (hp : 0 < X a b) : a ≠ b :=
  fun e => by subst b; simp [h.diag] at hp

theorem sub_add (h : X ≤ Y) : Y - X + X = Y := by
  funext i j
  exact Nat.sub_add_cancel (h i j)

theorem sub_le (X Y : Graph V) : X - Y ≤ X := fun _ _ => Nat.sub_le _ _

theorem le_add (X Y : Graph V) : X ≤ X + Y := fun _ _ => Nat.le_add_right _ _

theorem le_add' (X Y : Graph V) : Y ≤ X + Y := fun _ _ => Nat.le_add_left _ _

theorem swap_end (X Y Z : Graph V) : X + Y + Z = X + Z + Y := by ac_rfl

variable [Fintype V]

@[simp] theorem degree_add (X Y : Graph V) (i : V) :
    degree (X + Y) i = degree X i + degree Y i := sum_add_distrib

@[simp] theorem degree_scale (t : ℕ) (X : Graph V) (i : V) :
    degree (t • X) i = t * degree X i := by simp [degree, mul_sum]

@[simp] theorem mass_zero : mass (0 : Graph V) = 0 := by simp [mass, degree]

@[simp] theorem mass_add (X Y : Graph V) : mass (X + Y) = mass X + mass Y := by
  simp [mass, sum_add_distrib]

@[simp] theorem mass_scale (t : ℕ) (X : Graph V) : mass (t • X) = t * mass X := by
  simp [mass, mul_sum]

theorem mass_mono (h : X ≤ Y) : mass X ≤ mass Y :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => h i j

theorem exists_pair (pos : 0 < mass X) : ∃ i j, 0 < X i j := by
  by_contra! h
  have : X = 0 := by funext i j; exact Nat.eq_zero_of_le_zero (h i j)
  simp [this] at pos

theorem no_edges (hm : mass X = 0) : X = 0 := by
  funext i j
  change X i j = 0
  have u : X i j ≤ degree X i := single_le_sum (f := X i) (by simp) (mem_univ _)
  have v : degree X i ≤ mass X := single_le_sum (f := degree X) (by simp) (mem_univ _)
  omega

theorem exists_incident (hp : 0 < degree X a) : ∃ b, 0 < X a b := by
  by_contra! h
  have : ∀ j, X a j = 0 := fun j => Nat.eq_zero_of_le_zero (h j)
  simp [degree, this] at hp

theorem gap_le (h : X ≤ Y + Z) : gap X Y ≤ mass Z := by
  apply mass_mono
  intro i j
  have he : X i j ≤ Y i j + Z i j := h i j
  simp only [Pi.sub_apply]
  omega

theorem gap_triangle (X Y Z : Graph V) : gap X Z ≤ gap X Y + gap Y Z := by
  unfold gap
  rw [← mass_add]
  apply mass_mono
  intro i j
  simp only [Pi.sub_apply, Pi.add_apply]
  omega

theorem small_join {u v : ℕ} (h : Small X Y u) (g : Small Y Z v) :
    Small X Z (u+v) :=
  ⟨(gap_triangle X Y Z).trans (Nat.add_le_add h.1 g.1),
    (gap_triangle Z Y X).trans (by rw [add_comm u]; exact Nat.add_le_add g.2 h.2)⟩

variable [DecidableEq V]

omit [Fintype V] in
theorem edge_symm (a b : V) : edge a b = edge b a := by
  funext i j
  simp only [edge, add_comm]

omit [Fintype V] in
theorem edge_ok (hab : a ≠ b) : Valid (edge a b) := by
  constructor
  · intro i j
    simp only [edge, and_comm (a := j = _), add_comm]
  · intro i
    simp [edge]
    exact ⟨fun u v => hab (u.symm.trans v), fun u v => hab (v.symm.trans u)⟩

omit [Fintype V] in
theorem edge_le (h : Valid X) (hp : 0 < X a b) : edge a b ≤ X := by
  intro i j
  have ne := h.ne hp
  unfold edge
  split
  · rename_i he
    obtain ⟨rfl, rfl⟩ := he
    simp [ne]
    exact hp
  · split
    · rename_i he
      obtain ⟨rfl, rfl⟩ := he
      simp only [zero_add]
      rw [h.symm i j]
      exact hp
    · simp

@[simp] theorem edge_degree (a b i : V) :
    degree (edge a b) i = (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
  simp only [degree, edge, sum_add_distrib]
  congr 1 <;> split <;> simp_all

@[simp] theorem edge_mass (a b : V) : mass (edge a b) = 2 := by
  simp [mass, sum_add_distrib]

end IsomerDelay
