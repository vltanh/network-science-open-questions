module

public import FiberBound.Ports

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Incidence

variable {Q : Type}

variable {M : Type} [Group M]

open Monoid.CoprodI

lemma hop_inj (i : Q) : Function.Injective (hop (M := M) i) :=
  of_injective (M := fun _ : Q => M) i

@[simp] lemma hop_one (i : Q) : hop i (1:M) = 1 := map_one (_ : M →* Bags M Q)

lemma hop_prod (i : Q) (a b : M) : hop i a * hop i b = hop i (a*b) :=
  (map_mul (_ : M →* Bags M Q) a b).symm

@[simp] lemma hop_cancel (i : Q) (b : M) (x : Bags M Q) :
    hop i b⁻¹ * (hop i b * x) = x := by rw [← mul_assoc, hop_prod]; simp

lemma hop_ne {i : Q} {b : M} (h : b ≠ 1) (x : Bags M Q) :
    hop i b * x ≠ x := by
  intro he
  apply h
  exact hop_inj i (by rw [hop_one]; exact mul_right_cancel (he.trans (one_mul x).symm))

lemma countable_bags [Fintype Q] [Fintype M] : Countable (Bags M Q) := by
  rw [(Word.equiv (M := fun _ : Q => M)).countable_iff]
  exact (show Function.Injective (Word.toList (M := fun _ : Q => M)) from
    fun _ _ => Word.ext).countable

/-- The incident point towards the root bag. -/
def prior (x : Bags M Q) : Option Q := (Word.equiv x).fstIdx

@[simp] lemma prior_root : prior (1 : Bags M Q) = none := by
  change Word.fstIdx ((1 : Bags M Q) • (Word.empty : Word (fun _ : Q => M))) = none
  rw [one_smul]
  rfl

lemma prior_step {x : Bags M Q} {i : Q} {b : M} (h : prior x ≠ some i) (hb : b ≠ 1) :
    prior (hop i b * x) = some i := by
  unfold prior at h
  have e : Word.equiv (hop i b * x) =
      Word.cons (M := fun _ : Q => M) (i := i) b (Word.equiv x) h hb := by
    apply Word.equiv.symm.injective
    rw [Equiv.symm_apply_apply]
    change _ = Word.prod _
    rw [Word.prod_cons]
    have hx : Word.prod (Word.equiv x) = x := Word.equiv.symm_apply_apply _
    rw [hx]; rfl
  simp [prior,e]

lemma unique_parent {x : Bags M Q} {i : Q} {a b : M}
    (ha : prior (hop i a*x) ≠ some i) (hb : prior (hop i b*x) ≠ some i) : a = b := by
  by_contra h
  have hu := prior_step ha (show b*a⁻¹ ≠ 1 from mt mul_inv_eq_one.mp (Ne.symm h))
  rw [← mul_assoc, hop_prod, inv_mul_cancel_right] at hu
  exact hb hu

lemma unique_point {i j : Q} {a b : M} (ha : a ≠ 1) (hb : b ≠ 1)
    (he : hop i a = hop j b) : i = j ∧ a = b := by
  have h := prior_step (show prior (1:Bags M Q) ≠ some i by simp) ha
  rw [he,prior_step (by simp) hb] at h
  have hij := Option.some.inj h.symm
  subst j
  exact ⟨rfl,hop_inj i he⟩

lemma joined_symm {J : Finset Q} {v w : Flag M Q} (h : joined J v w) : joined J w v := by
  obtain ⟨i,hi,hj,b,hb,hw⟩ := h
  exact ⟨i,hj,hi,b⁻¹,inv_ne_one.mpr hb, by rw [hw,hop_cancel]⟩

lemma joined_irrefl (J : Finset Q) (v : Flag M Q) : ¬joined J v v := by
  rintro ⟨i, _, _, b, hb, he⟩
  exact hop_ne hb _ he.symm

lemma joined_shift (J : Finset Q) (x : Bags M Q) (v w : Flag M Q) :
    joined J (shift x v) (shift x w) ↔ joined J v w := by
  simp only [joined,shift_apply,← mul_assoc,mul_left_inj]

lemma connected [Fintype M] (hm : 1 < Fintype.card M)
    (J : Finset Q) (hj : 1 < J.card) (P : Flag M Q → Prop) (ho : P (1,1))
    (hs : ∀ v w, joined J v w → P v → P w) (v : Flag M Q) : P v := by
  obtain ⟨b,hb⟩ := Fintype.exists_ne_of_one_lt_card hm 1
  have via (x : Bags M Q) (σ τ : Equiv.Perm Q) (i : Q)
      (hσ : i ∈ chosen J σ) (hτ : i ∈ chosen J τ) (h : P (x,σ)) : P (x,τ) :=
    hs (hop i b*x,σ) _ (joined_symm ⟨i,hτ,hσ,b,hb,rfl⟩)
      (hs _ _ ⟨i,hσ,hσ,b,hb,rfl⟩ h)
  have within (x : Bags M Q) (σ τ : Equiv.Perm Q) (h : P (x,σ)) : P (x,τ) := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (chosen J σ).card from
      by rw [card_chosen]; omega)
    obtain ⟨j,hj'⟩ := card_pos.mp (show 0 < (chosen J τ).card from
      by rw [card_chosen]; omega)
    obtain ⟨υ,hu,hv⟩ := choose_pair J hj i j
    exact via _ υ τ j hv hj' (via _ σ υ i hi hu h)
  obtain ⟨x,σ⟩ := v
  suffices ∀ τ, P (x,τ) by exact this σ
  induction x using Monoid.CoprodI.induction_left with
  | one => exact fun τ => within _ _ _ ho
  | @mul i c y ih =>
    intro τ
    change P (hop i c * y, τ)
    by_cases hc : c = 1
    · simpa [hc] using ih τ
    obtain ⟨υ,hu,_⟩ := choose_pair J hj i i
    exact within _ υ τ (hs _ _ ⟨i,hu,hu,c,hc,rfl⟩ (ih υ))

end Incidence

end FiberBound
