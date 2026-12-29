module

public import FiberBound.Selection
public import FiberBound.Packing
public import FiberBound.Moments

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Layer

open Incidence
open scoped BigOperators

variable {Q : Type}

variable {N : Type} [Fintype N]

/-- A fixed embedding of the small ground set. -/
def liftFlag (u : N ↪ Q) (σ : Equiv.Perm N) : Equiv.Perm Q :=
  (Equiv.Perm.exists_extending_pair u (fun i => u (σ i))
    u.injective (u.injective.comp σ.injective)).choose

@[simp] lemma lift_apply (u : N ↪ Q) (σ : Equiv.Perm N) (i : N) :
    liftFlag u σ (u i) = u (σ i) :=
  (Equiv.Perm.exists_extending_pair u (fun i => u (σ i))
    u.injective (u.injective.comp σ.injective)).choose_spec i

lemma chosen_lift (u : N ↪ Q) (R : Finset N) (σ : Equiv.Perm N) :
    chosen (R.map u) (liftFlag u σ) = (chosen R σ).map u := by
  unfold chosen
  rw [map_map,map_map]
  congr 1
  ext; simp

def common (u : N ↪ Q) (R : Finset N) (a : Equiv.Perm N × Equiv.Perm N) : Finset Q :=
  (chosen R a.1 ∩ chosen R a.2).map u

lemma common_card (u : N ↪ Q) (R : Finset N) (σ τ : Equiv.Perm N) :
    (common u R (σ,τ)).card =
      (chosen (R.map u) (liftFlag u σ) ∩ chosen (R.map u) (liftFlag u τ)).card := by
  rw [chosen_lift,chosen_lift,← map_inter]
  rfl

omit [Fintype N] in
lemma common_le (u : N ↪ Q) (R : Finset N) (a : Equiv.Perm N × Equiv.Perm N) :
    (common u R a).card ≤ (R.map u).card := by
  rw [common,card_map,card_map]
  exact (card_le_card inter_subset_left).trans_eq (card_chosen R a.1)

lemma common_lt (u : N ↪ Q) (R : Finset N) (hr : R.Nonempty)
    (hn : R.card < Fintype.card N) :
    ∃ a, (common u R a).card < (R.map u).card := by
  obtain ⟨i,hi⟩ := hr
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
    (show R.card < univ.card from by simpa)
  refine ⟨(1,Equiv.swap i j),?_⟩
  simp only [common,card_map,chosen_one]
  apply card_lt_card
  exact ⟨inter_subset_left,fun h => hj (by simpa [mem_chosen] using (mem_inter.mp (h hi)).2)⟩

variable [Nonempty N]

lemma cross_bound {R : Finset N} (hr : R.Nonempty) (f g : Equiv.Perm N → N)
    (hf : ∀ σ, f σ ∈ chosen R σ) (hg : ∀ σ, g σ ∈ chosen R σ) :
    (𝔼 σ, 𝔼 τ, oneIf (f σ = g τ)) ≤ 𝔼 σ, 𝔼 τ, ratio R σ τ := by
  simp only [expect_eq_sum_div_card,← sum_div]
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
    (by positivity)
  have he (σ : Equiv.Perm N) : ∑ τ, oneIf (f σ = g τ) = (Incidence.load g (f σ):ℝ) := by
    rw [sum_oneIf]
    simp [Incidence.load,eq_comm]
  simp_rw [he]
  exact (collision_product g f).trans (by
    linarith [collision_bound R hr f hf,collision_bound R hr g hg])

variable [Fintype Q]

omit [Nonempty N] in
lemma induced_selector (u : N ↪ Q) (R : Finset N)
    (f : Equiv.Perm Q → Q) (hf : ∀ σ, f σ ∈ chosen (R.map u) σ)
    (π ρ : Equiv.Perm Q) (hr : ρ ∈ refinements (R.map u)) :
    ∃ g : Equiv.Perm N → N, (∀ σ, g σ ∈ chosen R σ) ∧
      ∀ σ, f (π*liftFlag u σ*ρ) = π (u (g σ)) := by
  have he (σ : Equiv.Perm N) :
      ∃ i ∈ chosen R σ, f (π*liftFlag u σ*ρ) = π (u i) := by
    have h := hf (π*liftFlag u σ*ρ)
    rw [chosen_refine _ _ _ hr,choose_product _ π,chosen_lift,mem_chosen] at h
    obtain ⟨i,hi,he⟩ := mem_map.mp h
    exact ⟨i,hi,(π.symm_apply_eq.mp he.symm)⟩
  choose g hg he' using he
  exact ⟨g,hg,he'⟩

lemma lift_bound (u : N ↪ Q) (R : Finset N) (hr : R.Nonempty)
    (f : Equiv.Perm Q → Q) (hf : ∀ σ, f σ ∈ chosen (R.map u) σ) :
    (𝔼 σ, 𝔼 τ, blur (R.map u) (agrees f) (liftFlag u σ) (liftFlag u τ)) ≤
      𝔼 σ, 𝔼 τ, ratio R σ τ := by
  have he (π ρ η : Equiv.Perm Q) (hρ : ρ ∈ refinements (R.map u))
      (hη : η ∈ refinements (R.map u)) :
      (𝔼 σ, 𝔼 τ, agrees f (π*liftFlag u σ*ρ) (π*liftFlag u τ*η)) ≤
       𝔼 σ, 𝔼 τ, ratio R σ τ := by
    obtain ⟨g,hg,hg'⟩ := induced_selector u R f hf π ρ hρ
    obtain ⟨h,hh,hh'⟩ := induced_selector u R f hf π η hη
    simp only [agrees,hg',hh',EmbeddingLike.apply_eq_iff_eq]
    exact cross_bound hr g h hg hh
  unfold blur
  simp_rw [expect_comm (univ : Finset (Equiv.Perm N)) (univ : Finset (Equiv.Perm Q)),
    expect_comm (univ : Finset (Equiv.Perm N)) (refinements (R.map u))]
  exact expect_le univ_nonempty fun π _ => expect_le (refinements_ne _) fun ρ hρ =>
    expect_le (refinements_ne _) fun η hη => he π ρ η hρ hη

end Layer

end FiberBound
