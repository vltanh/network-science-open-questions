module

public import FiberBound.VCopies
public import FiberBound.VFrequencies

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

namespace Phase

open Virtual.Tree Label

variable {A H Ω : Type} {B : Window A} {n : ℕ} [NeZero n]

/-- A permutation action, compatible neighboring tags and phase decreases
along matched arrows. -/
structure Model (B : Window A) (H Ω : Type) (n : ℕ) [NeZero n] where
  act : FreeGroup A →* Equiv.Perm Ω
  tag : Ω → Tag B H
  clock : Ω → Slot B H → ZMod n
  pair : ∀ ω d, linkedTags d (tag ω) (tag (act (letter d) ω))
  phase : ∀ ω d u v, overlap d u v →
    (tag ω).2 ((tag ω).1 u) = some d →
    clock (act (letter d) ω) ((tag (act (letter d) ω)).1 v) =
      clock ω ((tag ω).1 u) - 1

abbrev Extended (Ω I : Type) (n : ℕ) := Ω × (I → ZMod n)

def change (a : A) (s : Tag B H) (π : Equiv.Perm (Slot B H)) :
    Equiv.Perm (Slot B H → ZMod n) :=
  let c := fun i => if s.2 i = some (a,true) then (-1 : ZMod n) else 1
  (Equiv.addRight c).trans (π.arrowCongr (Equiv.refl _))

omit [NeZero n] in
lemma change_eval (a : A) (s : Tag B H) (π : Equiv.Perm (Slot B H))
    (φ : Slot B H → ZMod n) (i : Slot B H) :
    change a s π φ (π i) = φ i + if s.2 i = some (a,true) then -1 else 1 := by
  simp [change,Equiv.arrowCongr_apply]

def action (n : ℕ) [NeZero n] (T : Ω → Tag B H)
    (σ : A → Equiv.Perm Ω) (π : A → Ω → Equiv.Perm (Slot B H)) :
    FreeGroup A →* Equiv.Perm (Extended Ω (Slot B H) n) :=
  FreeGroup.lift fun a => Equiv.prodShear (σ a) fun ω => change a (T ω) (π a ω)

lemma forward (T : Ω → Tag B H) (σ : A → Equiv.Perm Ω)
    (π : A → Ω → Equiv.Perm (Slot B H))
    (a : A) (ω : Extended Ω (Slot B H) n) :
    action n T σ π (letter (a,true)) ω = (σ a ω.1,change a (T ω.1) (π a ω.1) ω.2) := by
  unfold action
  rw [show letter (a,true) = FreeGroup.of a from rfl,FreeGroup.lift_apply_of]
  rfl

lemma backward (T : Ω → Tag B H) (σ : A → Equiv.Perm Ω)
    (π : A → Ω → Equiv.Perm (Slot B H))
    (a : A) (ω : Extended Ω (Slot B H) n) :
    action n T σ π (letter (a,true)) (action n T σ π (letter (a,false)) ω) = ω := by
  rw [← Equiv.Perm.mul_apply,← map_mul]
  have he : letter (a,true) * letter (a,false) = 1 := back_right (a,true)
  rw [he,map_one]
  rfl

lemma build (n : ℕ) [NeZero n] (T : Ω → Tag B H) (σ : A → Equiv.Perm Ω)
    (hσ : ∀ a ω, linkedTags (a,true) (T ω) (T (σ a ω))) :
    ∃ M : Model B H (Extended Ω (Slot B H) n) n,
      M.tag = T ∘ Prod.fst ∧ M.clock = Prod.snd := by
  choose π hπ using hσ
  let F := action n T σ π
  let t := T ∘ Prod.fst (β := Slot B H → ZMod n)
  refine ⟨⟨F,t,Prod.snd,?_,?_⟩,rfl,rfl⟩
  · rintro ω ⟨a,b⟩
    cases b
    · let z := F (letter (a,false)) ω
      have he : F (letter (a,true)) z = ω := backward _ _ _ _ _
      have hh : linkedTags (a,true) (t z) (t (F (letter (a,true)) z)) := by
        unfold F
        rw [forward]
        exact ⟨π a z.1,hπ _ _⟩
      rw [he] at hh
      exact tag_inverse hh
    · unfold F
      rw [forward]
      exact ⟨π a ω.1,hπ _ _⟩
  · rintro ω ⟨a,b⟩ u v h hp
    cases b
    · let z := F (letter (a,false)) ω
      have he : F (letter (a,true)) z = ω := backward _ _ _ _ _
      have hu : overlap (a,true) v u := undo _ h
      have h' := hπ a z.1 v u hu
      have h₁ : σ a z.1 = ω.1 := by
        have h0 := congrArg Prod.fst he
        simpa only [F,forward] using h0
      have h₂ : change a (T z.1) (π a z.1) z.2 = ω.2 := by
        have h0 := congrArg Prod.snd he
        simpa only [F,forward] using h0
      rw [h₁] at h'
      have ht : (T z.1).2 ((T z.1).1 v) ≠ some (a,true) :=
        fun h => (h'.2.mp h) hp
      change z.2 ((T z.1).1 v) = ω.2 ((T ω.1).1 u) - 1
      rw [← h₂,← h'.1,change_eval,ite_eq_right ht,add_sub_cancel_right]
    · unfold F
      rw [forward]
      have h' := hπ a ω.1 u v h
      change change a (T ω.1) (π a ω.1) ω.2 ((T (σ a ω.1)).1 v) =
        ω.2 ((T ω.1).1 u) - 1
      change (T ω.1).2 ((T ω.1).1 u) = some (a,true) at hp
      rw [← h'.1,change_eval,ite_eq_left hp,sub_eq_add_neg]

end Phase

end Virtual

end FiberBound
