module

public import CliqueSubdivisions.ArmsSuppress

/-! Suppression with labelled branch stubs. Swapping matched pairs or
exchanging the two ends of one pair acts transitively on the branch stubs. -/

@[expose] public section

namespace CliqueSubdivisions.Pivot

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Arms Simplicity

variable {I V : Type} [DecidableEq I] [DecidableEq V] {m : ℕ}
    {v : Slot m → V} {π : Shuffle m} {i j : Slot m}

/-- First branch partner after suppression, extended by the identity outside the branch slots. -/
def kernel (v : Slot m → V) (π : Shuffle m) (i : Slot m) :=
  if i ∈ branches v then compressed v π i else i

lemma kernel_eq (π : Shuffle m) (hi : i ∈ branches v) : kernel v π i = compressed v π i :=
  ite_eq_left hi

lemma kernel_inside (π : Shuffle m) (hi : i ∈ branches v) : kernel v π i ∈ branches v := by
  rw [kernel_eq π hi]
  exact (law_branches v).inside π (mem_univ _) i hi

lemma kernel_ne (π : Shuffle m) (hi : i ∈ branches v) : kernel v π i ≠ i := by
  rw [kernel_eq π hi]
  exact (law_branches v).different π (mem_univ _) i hi

lemma kernel_back (v : Slot m → V) (π : Shuffle m) : Function.Involutive (kernel v π) := by
  intro i
  by_cases hi : i ∈ branches v
  · rw [kernel_eq π (kernel_inside π hi),kernel_eq π hi]
    exact (law_branches v).back π (mem_univ _) i hi
  simp [kernel,hi]

lemma terminal_mem (hi : compressed v π i ∈ branches v) :
    Reaches (mate π) (Arms.through v) i (compressed v π i) := by
  by_cases h : ∃ j, Reaches (mate π) (Arms.through v) i j
  · rw [compressed,terminal,dite_eq_left h]
    exact h.choose_spec
  rw [compressed,terminal,dite_eq_right h] at hi
  exact terminal_spec (mate_mate π) (through_seam v).back ((branch_iff v i).mp hi)

omit [DecidableEq V] in
lemma exchange {q : I → I} (hq : Function.Involutive q) {B : Finset I}
    (hs : ∀ i ∈ B, q i ∈ B) (hne : ∀ i ∈ B, q i ≠ i) {x y : I} (hx : x ∈ B) (hy : y ∈ B) :
    ∃ σ : Equiv.Perm I, σ x = y ∧ (∀ i, i ∉ B → σ i = i) ∧ ∀ i, q (σ i) = σ (q i) := by
  have hqx := hs x hx
  have hqy := hs y hy
  have h₁ := hne x hx
  have h₂ := hne y hy
  by_cases hxy : q x = y
  · subst y
    refine ⟨Equiv.swap x (q x),Equiv.swap_apply_left _ _,?_,?_⟩
    · intro i hi
      exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl;contradiction) (by rintro rfl;contradiction)
    intro i
    by_cases hi : i = x
    · subst i; rw [Equiv.swap_apply_left,Equiv.swap_apply_right,hq]
    by_cases hj : i = q x
    · subst i; rw [Equiv.swap_apply_right,hq,Equiv.swap_apply_left]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj, Equiv.swap_apply_of_ne_of_ne
      (fun he => hj ((hq i).symm.trans (congrArg q he))) (hq.injective.ne hi)]
  let σ : Equiv.Perm I := Equiv.swap x y * Equiv.swap (q x) (q y)
  have hyx : q y ≠ x := fun h => hxy ((congrArg q h).symm.trans (hq y))
  have hx' : σ x = y := by
    rw [show σ x = Equiv.swap x y (Equiv.swap (q x) (q y) x) by rfl,
      Equiv.swap_apply_of_ne_of_ne h₁.symm hyx.symm,Equiv.swap_apply_left]
  have hy' : σ y = x := by
    rw [show σ y = Equiv.swap x y (Equiv.swap (q x) (q y) y) by rfl,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hxy) h₂.symm,Equiv.swap_apply_right]
  have hx'' : σ (q x) = q y := by
    simp only [σ,Equiv.Perm.mul_apply,Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hyx h₂
  have hy'' : σ (q y) = q x := by
    simp only [σ,Equiv.Perm.mul_apply,Equiv.swap_apply_right]
    exact Equiv.swap_apply_of_ne_of_ne h₁ hxy
  have skip (i : I) (ha : i ≠ x) (hb : i ≠ y) (hc : i ≠ q x) (hd : i ≠ q y) : σ i = i := by
    simp only [σ,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hc hd,
      Equiv.swap_apply_of_ne_of_ne ha hb]
  refine ⟨σ,hx',fun i hi => skip i (by rintro rfl;contradiction)
    (by rintro rfl;contradiction) (by rintro rfl;contradiction) (by rintro rfl;contradiction),?_⟩
  intro i
  by_cases ha : i = x
  · rw [ha,hx',hx'']
  by_cases hb : i = y
  · rw [hb,hy',hy'']
  by_cases hc : i = q x
  · rw [hc,hx'',hq,hq,hx']
  by_cases hd : i = q y
  · rw [hd,hy'',hq,hq,hy']
  rw [skip i ha hb hc hd,skip (q i)
    (fun he => hc ((hq i).symm.trans (congrArg q he)))
    (fun he => hd ((hq i).symm.trans (congrArg q he)))
    (hq.injective.ne ha) (hq.injective.ne hb)]

lemma branch_map {σ : Shuffle m} (hσ : ∀ i, i ∉ branches v → σ i = i) (i : Slot m) :
    σ i ∈ branches v ↔ i ∈ branches v := by
  constructor
  · intro hi
    by_contra hn
    rw [hσ i hn] at hi
    exact hn hi
  intro hi
  by_contra hn
  rw [σ.injective (hσ _ hn)] at hn
  contradiction

lemma seam_map {σ : Shuffle m} (hσ : ∀ i, i ∉ branches v → σ i = i) (i : Slot m) :
    Arms.through v (σ i) = σ (Arms.through v i) := by
  by_cases hi : i ∈ branches v
  · rw [(branch_iff v _).mp ((branch_map hσ i).mpr hi),(branch_iff v _).mp hi]
  have hn : Arms.through v i ∉ branches v := by
    rw [branch_iff,(through_seam v).back,eq_comm]
    exact mt (branch_iff v _).mpr hi
  rw [hσ i hi,hσ _ hn]

lemma mate_map (π σ : Shuffle m) (i : Slot m) :
    mate (π * σ⁻¹) (σ i) = σ (mate π i) := by
  change σ (π.symm (turn (π (σ.symm (σ i))))) = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma kernel_map {σ : Shuffle m} (hσ : ∀ i, i ∉ branches v → σ i = i)
    (π : Shuffle m) (i : Slot m) :
    kernel v (π * σ⁻¹) (σ i) = σ (kernel v π i) := by
  by_cases hi : i ∈ branches v
  · rw [kernel_eq _ ((branch_map hσ _).mpr hi),kernel_eq _ hi]
    exact terminal_relabel (mate_mate π) (through_seam v).back ((branch_iff v i).mp hi)
      σ.injective (mate_map π σ) (seam_map hσ)
  simp [kernel,branch_map hσ,hi]

lemma kernel_preserve {σ : Shuffle m} (hσ : ∀ i, i ∉ branches v → σ i = i)
    {q : Slot m → Slot m} (hc : ∀ i, q (σ i) = σ (q i)) (π : Shuffle m) :
    kernel v (π * σ⁻¹) = q ↔ kernel v π = q := by
  constructor
  · intro he
    funext i
    exact σ.injective ((kernel_map hσ π i).symm.trans (by rw [he,hc]))
  intro he
  funext j
  obtain ⟨i,rfl⟩ := σ.surjective j
  rw [kernel_map hσ,he,hc]

lemma load_map {σ : Shuffle m} (hσ : ∀ i, i ∉ branches v → σ i = i)
    (π : Shuffle m) (hj : j ∈ branches v) :
    (univ.filter fun i => compressed v π i = j).card ≤
      (univ.filter fun i => compressed v (π * σ⁻¹) i = σ j).card := by
  refine card_le_card_of_injOn σ ?_ σ.injective.injOn
  intro i hi
  have he := (mem_filter.mp hi).2
  have hh := terminal_mem (v := v) (π := π) (i := i) (by rw [he];exact hj)
  rw [he] at hh
  obtain ⟨hf,k,hk⟩ := hh
  exact mem_filter.mpr ⟨mem_univ _,terminal_eq ⟨by rw [seam_map hσ,hf],k,
    hk.relabel σ.injective (mate_map π σ) (seam_map hσ)⟩⟩

end

end CliqueSubdivisions.Pivot
