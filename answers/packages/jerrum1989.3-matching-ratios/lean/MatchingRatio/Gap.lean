module

public import MatchingRatio.Local
public import MatchingRatio.Surplus

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] [Fintype V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

variable {F : Edges V} {a t m : ℝ} {i j : V}

/-- A gap separates the edge products inside F from those outside F. -/
structure Gap (G : Edges V) (b : Finset V → ℝ) (F : Edges V) (a t m : ℝ) : Prop
    extends Strong G b F a where
  tm : m ≤ t
  ta : t ≤ a
  top : ∀ x, height G b x ≤ m
  small : ∀ v x : V, ({v,x} : Finset V) ∈ G → ({v,x} : Finset V) ∉ F →
    height G b v * height G b x ≤ t

theorem Gap.cap (g : Gap G b F a t m) (v x : V) : C G b v x ≤ m :=
  (C_le _ _ v x).trans (g.top _)

theorem control_three (ne : u ≠ z) (ju : j ≠ u) (jz : j ≠ z)
    (h : Model G b K) (top : ∀ x, height G b x ≤ m) :
    Control G b {u,z,j} (m * height G b j) := by
  have mn := (h.h_nn j).trans (top j)
  intro y hy
  simp only [mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl|rfl
  · rw [erase_insert (by simp [ne,Ne.symm ju]),mul_comm]
    exact mul_le_mul (top _) (le_C _ _ _ _) (h.C_nn _ _) mn
  · rw [show ({u,y,j} : Finset V).erase y = {u,j} by ext; simp; grind,mul_comm]
    exact mul_le_mul (top _) (le_C _ _ _ _) (h.C_nn _ _) mn
  rw [show ({u,z,y} : Finset V).erase y = {u,z} by ext; simp; grind]
  exact mul_le_mul_of_nonneg_right ((C_le _ _ u z).trans (top _)) (h.h_nn _)

theorem Model.touch (h : Model G b K) (ju : j ≠ u) (jz : j ≠ z)
    (top : ∀ x, height G b x ≤ m) (e : ({y,j} : Finset V) ∈ G) :
    extra G b {u,z,j} y ≤ m := by
  unfold extra
  split
  · exact (h.h_nn j).trans (top j)
  rename_i yn
  have w := h.include_edge (A := {y,u,z,j}) e (by simp) (by simp)
  rw [show ({y,u,z,j} : Finset V) \ {y,j} = {u,z} by ext; simp at *; grind] at w
  exact w.trans ((C_le _ _ u z).trans (top _))

theorem Model.nearby (h : Model G b K) (g : Gap G b F a t m) (join : y ∈ cluster F x)
    (ne : u ≠ z) (ju : j ≠ u) (jz : j ≠ z) (e : ({y,j} : Finset V) ∈ G)
    (xi : height G b x * height G b i ≤ t) (yj : height G b y * height G b j ≤ t) :
    extra G b {u,z,j} x * height G b i * height G b y ≤
      (1 + (Fintype.card V : ℝ)^3) * m * t := by
  have mp := (h.h_pos x).trans_le (g.top x)
  have tp := mp.trans_le g.tm
  have ap := g.pos
  have iy := h.h_pos i
  have p := h.h_pos x
  have q := h.h_pos y
  have r := h.h_pos j
  have c := control_three ne ju jz h g.top
  have k := h.propagate g.toStrong (by positivity) c (reverse_cluster join)
  have f := h.touch ju jz g.top e
  apply le_of_mul_le_mul_right _ ap
  calc
    _ = (extra G b {u,z,j} x * height G b y * a) * height G b i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right k iy.le
    _ = extra G b {u,z,j} y * (height G b x * height G b i) * a +
        (Fintype.card V : ℝ)^3 * m * (height G b x * height G b i) *
          (height G b y * height G b j) := by ring
    _ ≤ m * t * a + (Fintype.card V : ℝ)^3 * m * t * a := by
      have k' := h.extra_nn {u,z,j} y
      have yja := yj.trans g.ta
      gcongr
    _ = _ := by ring

theorem Model.two_contacts (h : Model G b K) (g : Gap G b F a t m) (join : y ∈ cluster F x)
    (ne : u ≠ z) (ju : j ≠ u) (jz : j ≠ z) (iu : i ≠ u) (iz : i ≠ z) (ij : i ≠ j)
    (e : ({x,i} : Finset V) ∈ G) (f : ({y,j} : Finset V) ∈ G)
    (xi : height G b x * height G b i ≤ t) (yj : height G b y * height G b j ≤ t) :
    ratio G b {u,z,i,j} * (height G b x * height G b y) ≤
      3 * (Fintype.card V : ℝ)^3 * m * t := by
  have mp := (h.h_pos x).trans_le (g.top x)
  have tp := mp.trans_le g.tm
  have q := h.h_pos y
  have r := h.h_pos j
  have l := order_pos x
  have n : (1 : ℝ) ≤ (Fintype.card V : ℝ)^3 := one_le_pow₀ l
  have sq : (Fintype.card V : ℝ)^2 ≤ (Fintype.card V : ℝ)^3 := by
    rw [show 3 = 2+1 by rfl,pow_succ]
    exact le_mul_of_one_le_right (by positivity) l
  have c := control_three ne ju jz h g.top
  have step := h.extra_step (show ({i,x} : Finset V) ∈ G by rwa [pair_comm]) (by positivity) c
  have eq : extra G b {u,z,j} i = ratio G b {u,z,i,j} := by
    rw [extra,ite_eq_right (by simp [ij,iu,iz])]
    congr 1
    ext; simp; tauto
  rw [eq] at step
  have k := h.nearby g join ne ju jz f xi yj
  calc
    _ = ratio G b {u,z,i,j} * height G b x * height G b y := by rw [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right step q.le
    _ = (Fintype.card V : ℝ)^2 * m * (height G b y * height G b j) +
        extra G b {u,z,j} x * height G b i * height G b y := by ring
    _ ≤ (Fintype.card V : ℝ)^2 * m * t + (1 + (Fintype.card V : ℝ)^3) * m * t :=
      add_le_add (by gcongr) k
    _ = ((Fintype.card V : ℝ)^2 + 1 + (Fintype.card V : ℝ)^3) * m * t := by ring
    _ ≤ _ := by gcongr; linarith

end MatchingRatio
