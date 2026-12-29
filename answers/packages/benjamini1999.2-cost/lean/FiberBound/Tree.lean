module

public import FiberBound.TreeDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open Monoid.CoprodI
variable {H : Type}

abbrev Two := Multiplicative (ZMod 2)
def flipBit : Two := Multiplicative.ofAdd 1

lemma bitCases (b : Two) : b = 1 ∨ b = flipBit := by
  have h : ∀ a : Two, a = 1 ∨ a = flipBit := by decide
  exact h b

lemma bit_ne : flipBit ≠ 1 := by decide
lemma bit_sq : flipBit * flipBit = 1 := by decide

@[simp] lemma step_sq (i : H) : step i * step i = 1 := by
  let f : Two →* Base H := of (M := fun _ : H => Two) (i := i)
  change f flipBit * f flipBit = _
  rw [← map_mul, bit_sq, map_one]

@[simp] lemma step_cancel (i : H) (x : Base H) : step i * (step i * x) = x := by
  rw [← mul_assoc, step_sq, one_mul]

lemma base_induction {P : Base H → Prop} (x : Base H)
    (h : P 1) (s : ∀ i y, P y → P (step i * y)) : P x := by
  induction x using Monoid.CoprodI.induction_left with
  | one => exact h
  | @mul i b x ih =>
    rcases bitCases b with rfl | rfl
    · simpa using ih
    · exact s i x ih

/-- The label of the edge towards the root, if present. -/
def up (x : Base H) : Option H := (Word.equiv x).fstIdx

def depth (x : Base H) : ℕ := (Word.equiv x).toList.length

@[simp] lemma up_root : up (1 : Base H) = none := by
  change Word.fstIdx ((1 : Base H) • (Word.empty : Word (fun _ : H => Two))) = none
  rw [one_smul]
  rfl

@[simp] lemma depth_root : depth (1 : Base H) = 0 := by
  change (Word.toList ((1 : Base H) • (Word.empty : Word (fun _ : H => Two)))).length = 0
  rw [one_smul]
  rfl

lemma child {x : Base H} {i : H} (h : up x ≠ some i) :
    up (step i * x) = some i ∧ depth (step i * x) = depth x + 1 := by
  unfold up at h
  have e : Word.equiv (step i * x) =
      Word.cons (M := fun _ : H => Two) (i := i) flipBit (Word.equiv x) h bit_ne := by
    apply Word.equiv.symm.injective
    rw [Equiv.symm_apply_apply]
    change _ = Word.prod _
    rw [Word.prod_cons]
    have hx : Word.prod (Word.equiv x) = x := Word.equiv.symm_apply_apply _
    rw [hx]; rfl
  simp [up, depth, e]

lemma parent {x : Base H} {i : H} (h : up x = some i) :
    up (step i * x) ≠ some i ∧ depth x = depth (step i * x) + 1 := by
  have he : ∀ (w : Word (fun _ : H => Two)), w.fstIdx = some i →
      ∃ z : Base H, up z ≠ some i ∧ w.prod = step i * z := by
    intro w
    induction w using Word.consRecOn with
    | empty => simp [Word.fstIdx]
    | cons j m w hn hm _ =>
      rw [Word.fstIdx_cons]
      intro hij
      have hj := Option.some.inj hij
      subst j
      rcases bitCases m with h1 | rfl
      · exact (hm h1).elim
      refine ⟨Word.equiv.symm w, ?_, ?_⟩
      · simpa [up] using hn
      · rw [Word.prod_cons]; rfl
  obtain ⟨z, hzi, hz⟩ := he (Word.equiv x) h
  rw [show (Word.equiv x).prod = x from Word.equiv.symm_apply_apply _] at hz
  subst x
  rw [step_cancel]
  exact ⟨hzi, (child hzi).2⟩

lemma step_injective : Function.Injective (step (H := H)) := by
  intro i j hij
  have hl := (child (show up (1 : Base H) ≠ some i by simp)).1
  have hr := (child (show up (1 : Base H) ≠ some j by simp)).1
  rw [hij, hr] at hl
  exact Option.some.inj hl.symm

lemma up_none {x : Base H} : up x = none ↔ x = 1 := by
  constructor
  · intro h
    have e : (Word.equiv x).toList = [] := by
      simpa [up, Word.fstIdx] using h
    apply Word.equiv.injective
    apply Word.ext
    rw [e]
    change [] = Word.toList ((1 : Base H) • (Word.empty : Word (fun _ : H => Two)))
    rw [one_smul]
    rfl
  · rintro rfl; exact up_root

lemma step_ne (x : Base H) (i : H) : step i * x ≠ x := by
  intro e
  by_cases h : up x = some i
  · have d := (parent h).2
    rw [e] at d; omega
  · have d := (child h).2
    rw [e] at d; omega

lemma linked_symm {v w : Vertex H} (h : linked v w) : linked w v := by
  obtain ⟨i, hi, ha, hb⟩ := h
  exact ⟨i, by rw [hi, step_cancel], hb, ha⟩

lemma linked_irrefl (v : Vertex H) : ¬linked v v := by
  rintro ⟨i, e, _⟩
  exact step_ne _ _ e.symm

@[simp] lemma shift_apply {A : Type} [Group A] (x : A) (v : A × H) :
    shift x v = (v.1 * x,v.2) := rfl

lemma linked_shift (x : Base H) (v w : Vertex H) :
    linked (shift x v) (shift x w) ↔ linked v w := by
  simp only [linked, shift_apply, ← mul_assoc, mul_left_inj]

@[simp] lemma shift_one {A : Type} [Group A] : shift (1 : A) = Equiv.refl (A × H) := by
  ext ⟨x,a⟩ <;> simp

lemma shift_trans {A : Type} [Group A] (x y : A) : (shift (H := H) x).trans (shift y) = shift (x*y) := by
  ext ⟨u,a⟩ <;> simp [mul_assoc]

lemma move_apply {G V : Type} [Group G] (e : G ≃ V) (g : G) (v : V) :
    move e g v = e (g * e.symm v) := rfl

@[simp] lemma move_one {G V : Type} [Group G] (e : G ≃ V) :
    move e 1 = Equiv.refl (V) := by
  exact Equiv.ext fun v => by simp [move_apply]

@[simp] lemma move_mul {G V : Type} [Group G] (e : G ≃ V) (g t : G) (v : V) :
    move e g (move e t v) = move e (g*t) v := by
  simp [move_apply, mul_assoc]

lemma presentation.linked_move {G : Type} [Group G] {e : G ≃ Vertex H} {S : Finset G}
    (he : presentation e S) (g : G) (v w : Vertex H) :
    linked (move e g v) (move e g w) ↔ linked v w := by
  obtain ⟨a,rfl⟩ := e.surjective v
  obtain ⟨b,rfl⟩ := e.surjective w
  simp [move_apply, he.2.2.2.1, mul_assoc]

lemma inside_equiv (e : Equiv.Perm (Vertex H))
    (he : ∀ v w, linked (e v) (e w) ↔ linked v w) (K : Finset (Vertex H)) (v : Vertex H) :
    inside (K.map e.toEmbedding) (e v) = inside K v := by
  unfold inside induced
  rw [filter_map]
  simp [he]

variable [Fintype H]

/-- Vertices visited in at most n steps from x, with arbitrary edge labels. -/
def ball (x : Base H) : ℕ → Finset (Base H)
  | 0 => {x}
  | n+1 => ball x n ∪ ((ball x n) ×ˢ (univ : Finset H)).image
      (fun p => step p.2 * p.1)

lemma ball_mono (x : Base H) : Monotone (ball x) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

lemma ball_zero (x : Base H) (n : ℕ) : x ∈ ball x n :=
  ball_mono x (Nat.zero_le n) (by simp [ball])

lemma ball_step {x y : Base H} {n : ℕ} (h : y ∈ ball x n) (i : H) :
    step i * y ∈ ball x (n+1) :=
  mem_union_right _ (mem_image.mpr ⟨(y,i), mem_product.mpr ⟨h, mem_univ _⟩, rfl⟩)

lemma mem_ball {n : ℕ} {x : Base H} : x ∈ ball 1 n ↔ depth x ≤ n := by
  induction n generalizing x with
  | zero =>
    simp only [ball, mem_singleton]
    refine ⟨fun hx => hx ▸ depth_root.le, fun hd => ?_⟩
    cases hu : up x with
    | none => exact up_none.mp hu
    | some i => have hh := (parent hu).2; omega
  | succ n ih =>
    constructor
    · intro h
      rw [ball] at h
      rcases mem_union.mp h with h | h
      · exact Nat.le_succ_of_le (ih.mp h)
      obtain ⟨⟨y,i⟩,hp,rfl⟩ := mem_image.mp h
      have hd := ih.mp (mem_product.mp hp).1
      change depth (step i * y) ≤ n+1
      change depth y ≤ n at hd
      by_cases hu : up y = some i
      · have hh := (parent hu).2; omega
      · rw [(child hu).2]; omega
    · intro h
      cases hu : up x with
      | none => exact (up_none.mp hu).symm ▸ ball_zero _ _
      | some i =>
        have hle : depth (step i * x) ≤ n := by rw [(parent hu).2] at h; omega
        simpa using ball_step (ih.mpr hle) i

lemma base_countable (H : Type) [Fintype H] : Countable (Base H) := by
  have hs : Set.univ = ⋃ n : ℕ, ((ball (1 : Base H) n) : Set (Base H)) := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, mem_coe, mem_ball]
    exact iff_of_true trivial ⟨_, le_rfl⟩
  rw [← Set.countable_univ_iff, hs]
  exact Set.countable_iUnion fun n => (ball (1 : Base H) n).countable_toSet

/-- Reverse the oriented edges of an arbitrary finite set of fibers. -/
lemma reverse_sum (A : Finset (Base H)) (f : Base H → H → ℝ) :
    (∑ x ∈ A, ∑ i : H, if step i * x ∈ A ∧ up x = some i then f x i else 0) =
    ∑ y ∈ A, ∑ i : H, if step i * y ∈ A ∧ up y ≠ some i then f (step i * y) i else 0 := by
  rw [← sum_product', ← sum_product', ← sum_filter, ← sum_filter]
  let flip : Base H × H → Base H × H := fun p => (step p.2 * p.1, p.2)
  refine sum_bij' (fun p _ => flip p) (fun p _ => flip p) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x,i⟩ h
    simp at h
    simp [flip, h.1, h.2.1, (parent h.2.2).1]
  · rintro ⟨x,i⟩ h
    simp at h
    simp [flip, h.1, h.2.1, (child h.2.2).1]
  · rintro ⟨x,i⟩ _; simp [flip]
  · rintro ⟨x,i⟩ _; simp [flip]
  · rintro ⟨x,i⟩ _; simp [flip]

end FiberBound
