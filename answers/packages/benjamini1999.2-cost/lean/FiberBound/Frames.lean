module

public import FiberBound.Tree
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

/-- A color, a sign and a cyclic position along a segment. -/
abbrev State (H : Type) (n : ℕ) := H × Bool × Fin n

variable {H : Type} [Group H] {n : ℕ}

def port (s : State H n) (u : H) :=
  if s.2.1 then u * s.1⁻¹ else s.1 * u⁻¹

def down (s : State H n) (i : H) : Prop :=
  if s.2.1 then i = 1 else i ≠ 1

/-- Move the frame through label i. Reversing the sign reverses the phase change. -/
def cross (i : H) (s : State H n) : State H n :=
  ((if s.2.1 then i else i⁻¹) * s.1, !s.2.1,
    if down s i then (finRotate n).symm s.2.2 else finRotate n s.2.2)

@[simp] lemma cross_port (s : State H n) (u : H) :
    (cross (port s u) s).1 = u := by
  cases h : s.2.1 <;> simp [cross,port,h]

@[simp] lemma port_current (s : State H n) : port s s.1 = 1 := by simp [port]

lemma port_ne {s : State H n} {u v : H} (hne : u ≠ v) : port s u ≠ port s v := by
  intro e
  have h := congrArg (fun i => (cross i s).1) e
  simp [hne] at h

lemma reverse_down (s : State H n) (i : H) : down (cross i s) i ↔ ¬down s i := by
  cases h : s.2.1 <;> simp [cross,down,h]

lemma cross_twice (i : H) (s : State H n) : cross i (cross i s) = s := by
  rcases s with ⟨y,b,r⟩
  cases b <;> by_cases h : i = 1 <;> simp [cross,down,h,-finRotate_symm_apply,-finRotate_apply]

def crossPerm (n : ℕ) (i : H) : Equiv.Perm (State H n) :=
  ⟨cross i, cross i, cross_twice i, cross_twice i⟩

def bitAction (n : ℕ) (i : H) : Two →* Equiv.Perm (State H n) where
  toFun b := if b = 1 then 1 else crossPerm n i
  map_one' := by simp
  map_mul' a b := by
    rcases bitCases a with rfl | rfl <;> rcases bitCases b with rfl | rfl <;>
      simp [bit_ne,bit_sq]
    ext s
    all_goals simp [crossPerm,cross_twice]

/-- The free product transports a frame from the root to every tree vertex. -/
def travel (n : ℕ) : Base H →* Equiv.Perm (State H n) :=
  Monoid.CoprodI.lift (M := fun _ : H => Two) (bitAction n)

def state (s : State H n) (x : Base H) := travel n x s

@[simp] lemma state_root (s : State H n) : state s 1 = s := by simp [state]

lemma state_step (s : State H n) (x : Base H) (i : H) :
    state s (step i*x) = cross i (state s x) := by
  have h : travel n (step i) = crossPerm n i := by
    unfold travel
    change Monoid.CoprodI.lift (M := fun _ : H => Two) (bitAction n)
      (Monoid.CoprodI.of (i := i) flipBit) = _
    rw [Monoid.CoprodI.lift_of]
    simp [bitAction,bit_ne]
  unfold state
  rw [map_mul,h]
  rfl

lemma state_shift (s : State H n) (x y : Base H) :
    state (travel n x⁻¹ s) (y*x) = state s y := by
  simp [state,map_mul]

def active (p y : H) : Prop := y = 1 ∨ y = p

def back (p : H) (s : State H n) : H :=
  if s.2.1 then 1 else port s (if s.1 = 1 then p else 1)

lemma back_down {p : H} (hp : p ≠ 1) (s : State H n) : down s (back p s) := by
  cases h : s.2.1 with
  | true => simp [back,down,h]
  | false =>
    simp only [down,back,h,Bool.false_eq_true,ite_false]
    have he : (if s.1 = 1 then p else (1:H)) ≠ s.1 := by split <;> grind
    simpa using port_ne (s := s) he

lemma back_active {p : H} {s : State H n} (ha : active p s.1) :
    active p (cross (back p s) s).1 := by
  unfold back
  split
  · simpa [cross] using ha
  · rw [cross_port]
    split <;> simp [active]

lemma back_phase {p : H} (hp : p ≠ 1) {s : State H n} (hr : 0 < s.2.2.val) :
    (cross (back p s) s).2.2.val + 1 = s.2.2.val := by
  let : NeZero n := s.2.2.neZero
  have hne : s.2.2 ≠ 0 := Fin.val_ne_zero_iff.mp hr.ne'
  simp only [cross, back_down hp, ite_true, coe_finRotate_symm_of_ne_zero hne]
  omega

def previous (p : H) (s : State H n) (x : Base H) :=
  step (back p (state s x)) * x

def stem (p : H) (s : State H n) (x : Base H) :=
  (previous p s)^[((state s x).2.2.val)] x

lemma stem_back {p : H} (hp : p ≠ 1) (s : State H n) (x : Base H)
    (hr : 0 < (state s x).2.2.val) :
    stem p s x = stem p s (step (back p (state s x))*x) := by
  have hh := back_phase hp hr
  let y := step (back p (state s x))*x
  have hy : (state s y).2.2.val + 1 = (state s x).2.2.val := by
    unfold y
    rw [state_step]
    exact hh
  change (previous p s)^[((state s x).2.2.val)] x =
    (previous p s)^[((state s y).2.2.val)] y
  rw [← hy, Function.iterate_succ_apply]
  rfl

lemma stem_shift (p : H) (s : State H n) (x y : Base H) :
    stem p (travel n x⁻¹ s) (y*x) = stem p s y * x := by
  have hr (m : ℕ) : ∀ z, (previous p (travel n x⁻¹ s))^[m] (z*x) =
      (previous p s)^[m] z * x := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp only [previous,state_shift,mul_assoc]
  rw [stem,state_shift,hr]
  rfl

/-- An inactive fiber sends the port for color one to that neighbor. Its remaining
vertex goes to the neighbor of color p. -/
def home (p : H) (s : State H n) (v : Vertex H) : Base H :=
  let t := state s v.1
  if active p t.1 then v.1
  else step (if v.2 = port t 1 then port t p else port t 1) * v.1

def anchor (p : H) (s : State H n) (v : Vertex H) := stem p s (home p s v)

lemma anchor_shift (p : H) (s : State H n) (x : Base H) (v : Vertex H) :
    anchor p (travel n x⁻¹ s) (shift x v) = anchor p s v * x := by
  have he : home p (travel n x⁻¹ s) (shift x v) = home p s v * x := by
    simp only [home,shift_apply,state_shift,ite_mul,mul_assoc]
  rw [anchor, he, stem_shift]
  rfl

variable [Fintype H]

lemma stem_ball (p : H) (s : State H n) (x : Base H) :
    x ∈ ball (stem p s x) (state s x).2.2.val := by
  suffices ∀ m y, y ∈ ball ((previous p s)^[m] y) m by exact this _ _
  intro m
  induction m with
  | zero => intro y; simp [ball]
  | succ m ih =>
    intro y
    rw [Function.iterate_succ_apply]
    simpa [previous] using ball_step (ih (previous p s y)) (back p (state s y))

lemma anchor_ball (p : H) (s : State H n) (v : Vertex H) :
    v.1 ∈ ball (anchor p s v) n := by
  have hh : home p s v ∈ ball (anchor p s v) (n-1) :=
    ball_mono _ (Nat.le_pred_of_lt (state s (home p s v)).2.2.isLt)
      (stem_ball p s _)
  have hn : n-1+1 = n := Nat.sub_add_cancel (by have := s.2.2.isLt; omega)
  unfold home at hh
  dsimp only at hh
  split at hh
  · exact ball_mono _ (Nat.sub_le _ _) hh
  · let i := if v.2 = port (state s v.1) 1 then port (state s v.1) p else port (state s v.1) 1
    have he := ball_step hh i
    change step i * (step i * v.1) ∈ _ at he
    rwa [step_cancel,hn] at he

def region (p : H) (s : State H n) (v : Vertex H) : Finset (Vertex H) :=
  ((ball (anchor p s v) n) ×ˢ (univ : Finset H)).filter (fun w => anchor p s w = anchor p s v)

@[simp] lemma mem_region (p : H) (s : State H n) (v w : Vertex H) :
    w ∈ region p s v ↔ anchor p s w = anchor p s v := by
  rw [region, mem_filter]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  rw [← h]
  exact mem_product.mpr ⟨anchor_ball p s w,mem_univ _⟩

lemma region_cells (p : H) (s : State H n) : cells (region p s) := by
  refine ⟨fun v => by simp,fun v w hw => ?_⟩
  rw [mem_region] at hw
  ext z
  simp only [mem_region,hw]

lemma region_shift (p : H) (n : ℕ) (x : Base H) :
    ∃ τ : Equiv.Perm (State H n), ∀ s v, region p (τ s) (shift x v) =
      (region p s v).map (shift x).toEmbedding := by
  refine ⟨travel n x⁻¹, fun s v => ?_⟩
  ext w
  obtain ⟨z,rfl⟩ := (shift x).surjective w
  simp only [mem_region,mem_map_equiv,Equiv.symm_apply_apply,anchor_shift,mul_left_inj]

end FiberBound
