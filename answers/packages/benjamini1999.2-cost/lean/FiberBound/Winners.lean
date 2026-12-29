module

public import FiberBound.Ports

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Incidence

variable {Q : Type}

variable [Fintype Q] [Nonempty Q]

/-- A priority rule refined by a fixed tie order on the labels. -/
def priority (f : Q → ℕ) (i : Q) := f i * Fintype.card Q + (Fintype.equivFin Q i).val

omit [Nonempty Q] in
lemma priority_mono (f : Q → ℕ) {i j : Q} (h : f i < f j) :
    priority f i < priority f j := by
  have he := Nat.mul_le_mul_right (Fintype.card Q) (show f i + 1 ≤ f j from h)
  rw [add_mul,one_mul] at he
  unfold priority
  omega

omit [Nonempty Q] in
lemma priority_inj (f : Q → ℕ) : Function.Injective (priority f) := by
  intro i j h
  have he : f i = f j := by
    rcases lt_trichotomy (f i) (f j) with h'|h'|h'
    · exact ((priority_mono f h').ne h).elim
    · exact h'
    · exact ((priority_mono f h').ne h.symm).elim
  unfold priority at h
  rw [he] at h
  exact (Fintype.equivFin Q).injective (Fin.ext (Nat.add_left_cancel h))

def winner (f : Q → ℕ) (A : Finset Q) : Q :=
  if h : A.Nonempty then (exists_max_image _ (priority f) h).choose else Classical.arbitrary Q

lemma winner_spec (f : Q → ℕ) {A : Finset Q} (ha : A.Nonempty) :
    winner f A ∈ A ∧ ∀ i ∈ A, priority f i ≤ priority f (winner f A) := by
  rw [winner,dite_eq_left ha]
  exact (exists_max_image _ (priority f) ha).choose_spec

lemma winner_max (f : Q → ℕ) {A : Finset Q} {i : Q} (hi : i ∈ A) :
    f i ≤ f (winner f A) := by
  by_contra! h
  exact (priority_mono f h).not_ge ((winner_spec f ⟨_,hi⟩).2 i hi)

lemma winner_sub (f : Q → ℕ) {A B : Finset Q} (h : A ⊆ B) (hi : winner f B ∈ A) :
    winner f A = winner f B := by
  obtain ⟨ha,hm⟩ := winner_spec f ⟨_,hi⟩
  have hb := h ha
  exact priority_inj f (le_antisymm ((winner_spec f ⟨_,hb⟩).2 _ hb) (hm _ hi))

lemma winner_eq (f : Q → ℕ) {A B : Finset Q} (ha : A.Nonempty) (hb : B.Nonempty) :
    winner f A = winner f B ↔ winner f (A ∪ B) ∈ A ∩ B := by
  constructor
  · intro he
    have h : winner f (A ∪ B) ∈ A ∪ B :=
      (winner_spec f (ha.mono subset_union_left)).1
    rcases mem_union.mp h with h | h
    · rw [← winner_sub f subset_union_left h]
      exact mem_inter.mpr ⟨(winner_spec _ ha).1,by rw [he]; exact (winner_spec _ hb).1⟩
    · rw [← winner_sub f subset_union_right h]
      exact mem_inter.mpr ⟨by rw [← he]; exact (winner_spec _ ha).1,(winner_spec _ hb).1⟩
  · intro hi
    exact (winner_sub f subset_union_left (mem_inter.mp hi).1).trans
      (winner_sub f subset_union_right (mem_inter.mp hi).2).symm

def first (f : Q → ℕ) (A : Finset Q) (π : Equiv.Perm Q) : Q :=
  π.symm (winner f (chosen A π))

lemma first_mem (f : Q → ℕ) {A : Finset Q} (ha : A.Nonempty) (π : Equiv.Perm Q) :
    first f A π ∈ A :=
  (mem_chosen _ _ _).mp (winner_spec _ (show (chosen A π).Nonempty from ha.map)).1

lemma first_swap (f : Q → ℕ) {A : Finset Q} {i j : Q} (hi : i ∈ A) (hj : j ∈ A) :
    (∑ π : Equiv.Perm Q, if first f A π = i then (1:ℝ) else 0) =
    ∑ π : Equiv.Perm Q, if first f A π = j then (1:ℝ) else 0 := by
  let e : Equiv.Perm Q := Equiv.swap i j
  have he : chosen A e = A := by
    ext a
    rw [mem_chosen]
    by_cases h : a = i
    · simp [e,h,hi,hj]
    by_cases h' : a = j
    · simp [e,h',hi,hj]
    simp [e,Equiv.swap_apply_of_ne_of_ne h h']
  rw [← Equiv.sum_comp (Equiv.mulRight e)
    (fun π => if first f A π = j then (1:ℝ) else 0)]
  refine sum_congr rfl fun π _ => ?_
  have hπ : chosen A (π*e) = chosen A π := by
    rw [show chosen A (π*e) = chosen (chosen A e) π by unfold chosen; rw [map_map]; rfl,he]
  simp only [first,Equiv.coe_mulRight,hπ,Equiv.symm_apply_eq,Equiv.Perm.mul_apply,
    show e j = i by simp [e]]

lemma first_mean (f : Q → ℕ) {A : Finset Q} {i : Q} (hi : i ∈ A) :
    (∑ π : Equiv.Perm Q, if first f A π = i then (1:ℝ) else 0) =
    Fintype.card (Equiv.Perm Q) / (A.card:ℝ) := by
  rw [eq_div_iff (by exact_mod_cast (card_pos.mpr ⟨_,hi⟩).ne'),mul_comm,
    ← nsmul_eq_mul,← sum_const]
  have he (j : Q) (hj : j ∈ A) := first_swap f hi hj
  rw [sum_congr rfl he,sum_comm]
  simp [first_mem f (show A.Nonempty from ⟨_,hi⟩)]

lemma common_probability (f : Q → ℕ) {A B : Finset Q} (ha : A.Nonempty) (hb : B.Nonempty) :
    (∑ π : Equiv.Perm Q,
      if winner f (chosen A π) = winner f (chosen B π) then (1:ℝ) else 0) =
    Fintype.card (Equiv.Perm Q) * ((A ∩ B).card:ℝ) / (A ∪ B).card := by
  have he (π : Equiv.Perm Q) :
      (if winner f (chosen A π) = winner f (chosen B π) then (1:ℝ) else 0) =
      ∑ i ∈ A ∩ B, if first f (A ∪ B) π = i then (1:ℝ) else 0 := by
    rw [sum_ite_eq]
    have h : winner f (chosen A π) = winner f (chosen B π) ↔ first f (A ∪ B) π ∈ A ∩ B := by
      rw [winner_eq f (show (chosen A π).Nonempty from ha.map)
        (show (chosen B π).Nonempty from hb.map)]
      unfold first
      rw [← mem_chosen]
      simp only [chosen,map_union,map_inter]
    simp only [h]
  simp_rw [he]
  rw [sum_comm,sum_congr rfl (fun i hi =>
    first_mean f (mem_union_left B (mem_inter.mp hi).1)),sum_const,nsmul_eq_mul]
  ring

omit [Fintype Q] [Nonempty Q] in
lemma choose_product (J : Finset Q) (a σ : Equiv.Perm Q) :
    chosen J (a*σ) = chosen (chosen J σ) a := by
  unfold chosen
  rw [map_map]; rfl

def collisions (g : Equiv.Perm Q → Q) : ℝ :=
  ∑ σ, ∑ τ, if g σ = g τ then (1:ℝ) else 0

def ratio (J : Finset Q) (σ τ : Equiv.Perm Q) : ℝ :=
  ((chosen J σ ∩ chosen J τ).card:ℝ) / (chosen J σ ∪ chosen J τ).card

lemma winner_collisions (f : Q → ℕ) (J : Finset Q) (hj : J.Nonempty) :
    collisions (fun σ => winner f (chosen J σ)) = ∑ σ, ∑ τ, ratio J σ τ := by
  let g (σ : Equiv.Perm Q) := winner f (chosen J σ)
  have he (π : Equiv.Perm Q) : collisions g =
      ∑ σ, ∑ τ, if g (π*σ) = g (π*τ) then (1:ℝ) else 0 := by
    rw [collisions,← Equiv.sum_comp (Equiv.mulLeft π)
      (fun σ => ∑ τ, if g σ = g τ then (1:ℝ) else 0)]
    exact sum_congr rfl fun σ _ => (Equiv.sum_comp (Equiv.mulLeft π)
      (fun τ => if g (π*σ) = g τ then (1:ℝ) else 0)).symm
  apply mul_left_cancel₀ (show (Fintype.card (Equiv.Perm Q):ℝ) ≠ 0 from
    by exact_mod_cast (Fintype.card_pos (α := Equiv.Perm Q)).ne')
  change _ * collisions g = _
  conv_lhs =>
    rw [← card_univ, ← nsmul_eq_mul, ← sum_const,sum_congr rfl (fun π _ => he π),sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  simp only [g,choose_product J _ _,ratio, ← mul_div_assoc]
  exact common_probability f ((show (chosen J σ).Nonempty from hj.map))
    ((show (chosen J τ).Nonempty from hj.map))

end Incidence

end FiberBound
