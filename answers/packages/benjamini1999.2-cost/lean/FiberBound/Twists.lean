module

public import FiberBound.Joint

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Layer

open Incidence
open scoped BigOperators

variable {Q : Type}

variable [Fintype Q]

/-- Reorder the flag while preserving its chosen set. -/
def refinements (J : Finset Q) := univ.filter fun ρ => chosen J ρ = J

@[simp] lemma mem_refinements (J : Finset Q) (ρ : Equiv.Perm Q) :
    ρ ∈ refinements J ↔ chosen J ρ = J := by simp [refinements]

lemma refinements_ne (J : Finset Q) : (refinements J).Nonempty := ⟨1,by simp⟩

lemma chosen_refine (J : Finset Q) (σ ρ : Equiv.Perm Q) (h : ρ ∈ refinements J) :
    chosen J (σ*ρ) = chosen J σ := by
  rw [choose_product, (mem_refinements _ _).mp h]

lemma refine_shift {J : Finset Q} {ρ : Equiv.Perm Q} (h : ρ ∈ refinements J)
    (η : Equiv.Perm Q) : ρ*η ∈ refinements J ↔ η ∈ refinements J := by
  simp only [mem_refinements,choose_product J ρ η]
  conv_lhs => rhs; rw [← (mem_refinements _ _).mp h]
  exact (Finset.map_injective _).eq_iff

def blur (J : Finset Q) (F : Equiv.Perm Q → Equiv.Perm Q → ℝ)
    (σ τ : Equiv.Perm Q) : ℝ :=
  𝔼 π : Equiv.Perm Q, 𝔼 ρ ∈ refinements J, 𝔼 η ∈ refinements J, F (π*σ*ρ) (π*τ*η)

lemma blur_shift (J : Finset Q) (F : Equiv.Perm Q → Equiv.Perm Q → ℝ)
    (σ τ π ρ η : Equiv.Perm Q) (hr : ρ ∈ refinements J) (hs : η ∈ refinements J) :
    blur J F (π*σ*ρ) (π*τ*η) = blur J F σ τ := by
  unfold blur
  refine Fintype.expect_equiv (Equiv.mulRight π) _ _ fun δ => ?_
  refine expect_equiv (Equiv.mulLeft ρ) (fun i => (refine_shift hr i).symm) fun i _ => ?_
  refine expect_equiv (Equiv.mulLeft η) (fun j => (refine_shift hs j).symm) fun j _ => ?_
  simp [mul_assoc]

lemma blur_same (J : Finset Q) (F : Equiv.Perm Q → Equiv.Perm Q → ℝ)
    {σ τ α β : Equiv.Perm Q}
    (he : (chosen J σ ∩ chosen J τ).card = (chosen J α ∩ chosen J β).card) :
    blur J F σ τ = blur J F α β := by
  obtain ⟨π,h₁,h₂⟩ := simultaneous (by simp) (by simp) he
  have hr : (π*σ)⁻¹*α ∈ refinements J := by
    rw [mem_refinements,choose_product,← h₁,← choose_product,← choose_product]
    simp
  have hs : (π*τ)⁻¹*β ∈ refinements J := by
    rw [mem_refinements,choose_product,← h₂,← choose_product,← choose_product]
    simp
  simpa only [mul_inv_cancel_left] using (blur_shift J F σ τ π _ _ hr hs).symm

def trials (J L : Finset Q) (F : Equiv.Perm Q → Equiv.Perm Q → ℝ) : ℝ :=
  𝔼 σ ∈ eligible J L, 𝔼 τ ∈ eligible J L, F σ τ

lemma trials_add (J L : Finset Q) (F H : Equiv.Perm Q → Equiv.Perm Q → ℝ) :
    trials J L (fun σ τ => F σ τ + H σ τ) = trials J L F + trials J L H := by
  simp only [trials, expect_add_distrib]

lemma trials_le (J L : Finset Q) {F H : Equiv.Perm Q → Equiv.Perm Q → ℝ}
    (h : ∀ σ ∈ eligible J L, ∀ τ ∈ eligible J L, F σ τ ≤ H σ τ) :
    trials J L F ≤ trials J L H :=
  expect_le_expect fun σ hσ => expect_le_expect (h σ hσ)

lemma trial_shift (J L : Finset Q) (F : Equiv.Perm Q → Equiv.Perm Q → ℝ)
    (π ρ η : Equiv.Perm Q) (hr : ρ ∈ refinements J) (hs : η ∈ refinements J) :
    trials J L (fun σ τ => F (π*σ*ρ) (π*τ*η)) = trials J (chosen L π) F := by
  have he (σ θ : Equiv.Perm Q) (h : θ ∈ refinements J) :
      σ ∈ eligible J L ↔ π*σ*θ ∈ eligible J (chosen L π) := by
    rw [mem_eligible,mem_eligible,chosen_refine J _ _ h,choose_product J π,chosen_sub]
  refine expect_equiv ((Equiv.mulLeft π).trans (Equiv.mulRight ρ))
    (fun σ => he σ ρ hr) fun σ _ => ?_
  exact expect_equiv ((Equiv.mulLeft π).trans (Equiv.mulRight η))
    (fun τ => he τ η hs) (fun _ _ => rfl)

lemma trials_blur (J L : Finset Q) (F : Equiv.Perm Q → Equiv.Perm Q → ℝ) :
    trials J L (blur J F) = 𝔼 π, trials J (chosen L π) F := by
  have he (π : Equiv.Perm Q) :
      trials J L (fun σ τ => 𝔼 ρ ∈ refinements J, 𝔼 η ∈ refinements J, F (π*σ*ρ) (π*τ*η)) =
      trials J (chosen L π) F := by
    unfold trials
    simp_rw [expect_comm (eligible J L) (refinements J)]
    refine Eq.trans ?_ (expect_const (refinements_ne J) _)
    refine expect_congr rfl fun ρ hr => ?_
    exact (expect_congr rfl fun η hs => trial_shift J L F π ρ η hr hs).trans
      (expect_const (refinements_ne J) _)
  unfold trials blur
  simp_rw [expect_comm (eligible J L) univ]
  exact expect_congr rfl fun π _ => he π

end Layer

end FiberBound
