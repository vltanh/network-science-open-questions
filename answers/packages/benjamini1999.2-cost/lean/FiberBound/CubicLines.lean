module

public import FiberBound.CubicCount
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Cubic

namespace Lines

variable {n : ℕ}

abbrev Point (n : ℕ) := Bool × Fin n

def prior (s : Point n) : Direction := if s.1 then 0 else 1

def across (i : Direction) (s : Point n) : Point n :=
  if i = 0 ∨ i = 1 then
    (!s.1,if prior s = i then (finRotate n).symm s.2 else finRotate n s.2)
  else s

lemma reverse (i : Direction) (s : Point n) (h : prior s = i) :
    prior (across i s) ≠ i := by
  subst i
  obtain ⟨b,r⟩ := s
  cases b <;> simp [prior,across]

lemma twice (i : Direction) (s : Point n) : across i (across i s) = s := by
  obtain ⟨b,r⟩ := s
  by_cases hi : i = 0 ∨ i = 1
  · rcases hi with rfl|rfl <;> cases b <;>
      simp [across,prior,-finRotate_symm_apply,-finRotate_apply]
  · simp only [across,ite_eq_right hi]

def cross (n : ℕ) (i : Direction) : Equiv.Perm (Point n) :=
  ⟨across i,across i,twice i,twice i⟩

def pair (n : ℕ) (i : Direction) : Two →* Equiv.Perm (Point n) where
  toFun b := if b = 1 then 1 else cross n i
  map_one' := by simp
  map_mul' a b := by
    rcases bitCases a with rfl | rfl <;> rcases bitCases b with rfl | rfl <;>
      simp [bit_ne,bit_sq]
    ext s
    all_goals simp [cross,twice]

def travel (n : ℕ) : TreeNode →* Equiv.Perm (Point n) :=
  Monoid.CoprodI.lift (M := fun _ : Direction => Two) (pair n)

def state (s : Point n) (x : TreeNode) := travel n x s

@[simp] lemma state_root (s : Point n) : state s 1 = s := by simp [state]

lemma state_step (s : Point n) (x : TreeNode) (i : Direction) :
    state s (step i*x) = across i (state s x) := by
  have h : travel n (step i) = cross n i := by
    unfold travel
    change Monoid.CoprodI.lift (M := fun _ : Direction => Two) (pair n)
      (Monoid.CoprodI.of (i := i) flipBit) = _
    rw [Monoid.CoprodI.lift_of]
    simp [pair,bit_ne]
  unfold state
  rw [map_mul,h]
  rfl

lemma state_shift (s : Point n) (x y : TreeNode) :
    state (travel n x⁻¹ s) (y*x) = state s y := by simp [state,map_mul]

lemma phase (s : Point n) (hr : 0 < s.2.val) :
    (across (prior s) s).2.val + 1 = s.2.val := by
  let _ : NeZero n := s.2.neZero
  have hne : s.2 ≠ 0 := Fin.val_ne_zero_iff.mp hr.ne'
  have hp : prior s = 0 ∨ prior s = 1 := by unfold prior;split <;> simp
  simp only [across,hp,ite_true,coe_finRotate_symm_of_ne_zero hne]
  omega

def previous (s : Point n) (x : TreeNode) := step (prior (state s x)) * x
def anchor (s : Point n) (x : TreeNode) := (previous s)^[(state s x).2.val] x

lemma anchor_previous (s : Point n) (x : TreeNode) (hr : 0 < (state s x).2.val) :
    anchor s x = anchor s (step (prior (state s x))*x) := by
  let y := step (prior (state s x))*x
  have hy : (state s y).2.val + 1 = (state s x).2.val := by
    unfold y
    rw [state_step]
    exact phase _ hr
  change (previous s)^[(state s x).2.val] x = (previous s)^[(state s y).2.val] y
  rw [← hy,Function.iterate_succ_apply]
  rfl


lemma anchor_shift (s : Point n) (x y : TreeNode) :
    anchor (travel n x⁻¹ s) (y*x) = anchor s y * x := by
  have hr (m : ℕ) : ∀ z, (previous (travel n x⁻¹ s))^[m] (z*x) =
      (previous s)^[m] z * x := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro z
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      simp only [previous,state_shift,mul_assoc]
  rw [anchor,state_shift,hr]
  rfl

lemma anchor_ball (s : Point n) (x : TreeNode) : x ∈ ball (anchor s x) n := by
  suffices ∀ m y, y ∈ ball ((previous s)^[m] y) m by
    exact ball_mono _ (state s x).2.isLt.le (this _ x)
  intro m
  induction m with
  | zero => intro y; simp [ball]
  | succ m ih =>
    intro y
    rw [Function.iterate_succ_apply]
    simpa [previous] using ball_step (ih (previous s y)) (prior (state s y))

def cluster (s : Point n) (v : Corner) : Finset Corner :=
  ((ball (anchor s v.1) n) ×ˢ (univ : Finset Seat)).filter fun w => anchor s w.1 = anchor s v.1

@[simp] lemma cluster_iff (s : Point n) (v w : Corner) :
    w ∈ cluster s v ↔ anchor s w.1 = anchor s v.1 := by
  rw [cluster,mem_filter]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  rw [← h]
  exact mem_product.mpr ⟨anchor_ball s _,mem_univ _⟩

lemma cluster_cells (s : Point n) : cells (cluster s) := by
  refine ⟨fun v => by simp,fun v w hw => ?_⟩
  rw [cluster_iff] at hw
  ext z
  simp only [cluster_iff,hw]

lemma cluster_shift (n : ℕ) (x : TreeNode) :
    ∃ τ : Equiv.Perm (Point n), ∀ s v, cluster (τ s) (shift x v) =
      (cluster s v).map (shift x).toEmbedding := by
  refine ⟨travel n x⁻¹,fun s v => ?_⟩
  ext w
  obtain ⟨z,rfl⟩ := (shift x).surjective w
  rw [mem_map_equiv,Equiv.symm_apply_apply]
  simp only [cluster_iff,shift_apply,anchor_shift,
    mul_left_inj]

def out (s : Point n) (u : Seat) : ℝ :=
  if prior s = port u ∧ 0 < s.2.val then 1 else 0

lemma root_degree (s : Point n) (u : Seat) :
    2 + out s u + out (across (port u) s) u ≤
      induced joined (cluster s (1,u)) (1,u) := by
  rw [Count.degree]
  simp only [Count.mem_seats,cluster_iff,ite_true]
  have h (x : TreeNode) (hp : prior (state s x) = port u ∧ 0 < (state s x).2.val) :
      anchor s x = anchor s (step (port u)*x) := by
    rw [← hp.1]
    exact anchor_previous s x hp.2
  unfold out
  split
  · rename_i hp
    have hx := h 1 (by simpa using hp)
    have hr := reverse _ _ hp.1
    rw [ite_eq_right (fun h => hr h.1),ite_eq_left hx.symm]
    norm_num
  · split
    · rename_i hp
      have hx := h (step (port u)*1) (by rwa [state_step,state_root])
      rw [step_cancel] at hx
      rw [ite_eq_left hx]
      norm_num
    · split <;> norm_num


lemma out_sum (s : Point n) :
    ∑ u, out s u = if 0 < s.2.val then (2:ℝ) else 0 := by
  by_cases h : 0 < s.2.val
  · simp only [out,h,and_true,ite_true,sum_boole]
    have he : (univ.filter fun u => prior s = port u) = positions (prior s) := by
      ext u; simp [positions,eq_comm]
    rw [he,two_positions]
    norm_num
  · simp [out,h]

lemma out_total [NeZero n] :
    ∑ s : Point n, ∑ u, out s u = 4 * ((n:ℝ)-1) := by
  have he : (univ.filter fun i : Fin n => 0 < i.val) = univ.erase 0 := by
    ext i
    simp [Nat.pos_iff_ne_zero]
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [Fintype.sum_prod_type]
  simp only [out_sum,← sum_filter,he,sum_const,card_univ,nsmul_eq_mul,
    card_erase_of_mem (mem_univ (0:Fin n)),Fintype.card_fin,Fintype.card_bool,Nat.cast_sub hn]
  ring

lemma degree_total [NeZero n] :
    24 * (Fintype.card (Point n) : ℝ) - 8 ≤
      ∑ s : Point n, ∑ u, induced joined (cluster s (1,u)) (1,u) := by
  have hr : ∑ s : Point n, ∑ u, out (across (port u) s) u = 4 * ((n:ℝ)-1) := by
    rw [← out_total,sum_comm]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun u _ => Equiv.sum_comp (cross n (port u)) (fun s => out s u)
  apply LE.le.trans _ (sum_le_sum fun s _ => sum_le_sum fun u _ => root_degree s u)
  simp only [sum_add_distrib,hr,out_total,sum_const,card_univ,nsmul_eq_mul]
  simp [Seat,Point]
  linarith

end Lines

end Cubic

end FiberBound
