module

public import FiberBound.AxisCriterion

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

namespace Density

def fractions (A : Finset ℕ) : Set ℝ :=
  {ρ : ℝ | ∃ (T : Set ℤ) (P : ℕ), packing A T ∧ 0 < P ∧
    repeats T P ∧ ρ = covered A T P}

def copy (T : Set ℤ) (L M : ℕ) : Set ℤ :=
  {x : ℤ | (x+M) % (L+2*(M:ℤ)) - M ∈ T ∧ (x+M) % (L+2*(M:ℤ)) < L+(M:ℤ)}

lemma copied (T : Set ℤ) (L M : ℕ) : repeats (copy T L M) (L+2*M) := by
  intro x
  have he : (x+((L+2*M:ℕ):ℤ)+M) % (L+2*(M:ℤ)) = (x+M) % (L+2*(M:ℤ)) := by
    rw [show x+((L+2*M:ℕ):ℤ)+M = x+M+(L+2*(M:ℤ)) by omega,Int.add_emod_right]
  simp only [copy,Set.mem_ofPred_eq,he]

variable {A : Finset ℕ} {T : Set ℤ} {L : ℕ} {δ : ℝ}

lemma copied_packing (hL : 0 < L) (hp : packing A T) :
    packing A (copy T L (A.sup id)) := by
  let M := A.sup id
  let P := (L:ℤ)+2*(M:ℤ)
  have hP : P ≠ 0 := by unfold P; omega
  intro x i hi j hj hx hy
  have aux (t : ℕ) (ht : t ∈ A) (h : x-t ∈ copy T L M) :
      (x+M)%P - M - t ∈ T := by
    have hm : t ≤ M := le_sup (f:=id) ht
    have hl := Int.emod_nonneg (x-t+M) hP
    have hu : (x-t+M)%P < L+(M:ℤ) := h.2
    have he := Int.emod_add_emod (x-t+M) P t
    rw [Int.emod_eq_of_lt (by omega) (by unfold P at *; omega),
      show x-t+M+t=x+M by omega] at he
    rw [←he,show (x-t+M)%P +t -M -t=(x-t+M)%P -M by ring]
    exact h.1
  exact hp _ i hi j hj (aux i hi hx) (aux j hj hy)

lemma copy_hit {x : ℕ} (hx : x < L) (h : hit A T x) :
    hit A (copy T L (A.sup id)) x := by
  obtain ⟨i,hi,hh⟩ := h
  have hm : i ≤ A.sup id := le_sup (f:=id) hi
  refine ⟨i,hi,?_⟩
  simp only [copy,Set.mem_ofPred_eq]
  rw [Int.emod_eq_of_lt (by omega) (by omega),add_sub_cancel_right]
  exact ⟨hh,by omega⟩

lemma bounded (A : Finset ℕ) :
    ∃ δ ∈ Set.Icc (0:ℝ) 1, IsLUB (fractions A) δ := by
  have h₀ : 0 ∈ fractions A := by
    refine ⟨∅,1,?_,one_pos,?_,?_⟩
    · simp [packing]
    · simp [repeats]
    simp [covered,hit]
  have h₁ : 1 ∈ upperBounds (fractions A) := by
    rintro _ ⟨T,P,_,hP,_,rfl⟩
    rw [covered,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast le_trans (card_filter_le _ _) (card_range P).le
  have h := isLUB_csSup (Set.nonempty_of_mem h₀) ⟨_,h₁⟩
  exact ⟨_,⟨h.1 h₀,h.2 h₁⟩,h⟩

lemma interval (hδ : IsLUB (fractions A) δ) (hL : 0 < L) (hp : packing A T) :
    covered A T L ≤ δ * (L+2*((A.sup id : ℕ):ℝ)) / L := by
  let M := A.sup id
  have h := hδ.1 (show covered A (copy T L M) (L+2*M) ∈ fractions A from
    ⟨_,_,copied_packing hL hp,by omega,copied T L M,rfl⟩)
  rw [covered,div_le_iff₀ (by positivity)] at h
  push_cast at h
  rw [covered]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
  have hh := mem_range.mp h₁
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),copy_hit hh h₂⟩

lemma passing {x y C : ℝ} (hh : ∀ L : ℕ, 0 < L → (x-y)*L ≤ C) : x ≤ y := by
  by_contra! h
  obtain ⟨L,hL⟩ := exists_nat_gt (max 0 (C/(x-y)))
  have h₁ : (0:ℝ) < L := lt_of_le_of_lt (le_max_left _ _) hL
  have h₂ := (div_lt_iff₀ (sub_pos.mpr h)).mp (lt_of_le_of_lt (le_max_right _ _) hL)
  exact h₂.not_ge ((mul_comm _ _).le.trans (hh L (by exact_mod_cast h₁)))

lemma upper (h₀ : 0 ∈ A) (h₁ : A.gcd id = 1) {b : ℝ}
    (hb : IsLUB (bondScores (adjacent A) frame (jumps A)) b)
    (hδ : IsLUB (fractions A) δ) :
    2*(A.card:ℝ)*(1-δ) ≤ (2*(A.card:ℝ)-1)*(2*(A.card:ℝ)-b) := by
  let M := A.sup id
  apply passing (C:=4*(A.card:ℝ)*δ*M)
  intro L hL
  have h := atSup h₀ h₁ hb L hL _ (fun T hp => interval hδ hL hp)
  have he : (0:ℝ) < L := by exact_mod_cast hL
  change 2*(A.card:ℝ)*(1-δ*(L+2*(M:ℝ))/L) ≤ _ at h
  field_simp at h
  linarith

lemma lower (h₀ : 0 ∈ A) {b : ℝ} (hb : IsLUB (Virtual.periodic (adjacent A) frame) b)
    (hδ : IsLUB (fractions A) δ) :
    2+(2*(A.card:ℝ)-2)*δ ≤ b := by
  have ha : ∀ x ∈ fractions A, 2+(2*(A.card:ℝ)-2)*x ≤ b := by
    rintro _ ⟨T,P,hp,hP,ht,rfl⟩
    exact atPeriodic h₀ hb hp P hP ht
  have h : (1:ℝ) ≤ A.card := by exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨0,h₀⟩)
  rcases eq_or_lt_of_le h with he | he
  · have hh := ha _ (show covered A ∅ 1 ∈ fractions A from
      ⟨∅,1,by simp [packing],one_pos,by simp [repeats],rfl⟩)
    rw [←he] at hh ⊢
    simpa using hh
  have hp : 0 < 2*(A.card:ℝ)-2 := by linarith
  rw [add_comm,←le_sub_iff_add_le,mul_comm _ δ,←le_div_iff₀ hp]
  apply hδ.2
  intro x hx
  rw [le_div_iff₀ hp]
  linarith [ha _ hx]

end Density

/-- Companion Corollary 18 `cor:packingBounds`.
The supremum of periodic coverage bounds the gap from both sides. -/
theorem packingBounds (A : Finset ℕ) (h₀ : 0 ∈ A) (h₁ : A.gcd id = 1)
    (b : ℝ) (hb : IsLUB (bondScores (adjacent A) frame (jumps A)) b) :
    ∃ δ ∈ Set.Icc (0:ℝ) 1,
      IsLUB {ρ : ℝ | ∃ (T : Set ℤ) (P : ℕ), packing A T ∧ 0 < P ∧
        repeats T P ∧ ρ = covered A T P} δ ∧
      2+(2*(A.card:ℝ)-2)*δ ≤ b ∧
      2*(A.card:ℝ)*(1-δ) ≤ (2*(A.card:ℝ)-1)*(2*(A.card:ℝ)-b) ∧
      (δ = 1 ↔ tiles A) := by
  obtain ⟨δ,hi,hδ⟩ := Density.bounded A
  obtain ⟨t,ht,hp,_,hLe,heq⟩ := tilingCriterion A h₀ h₁
  rw [ht.unique hb] at hp hLe heq
  have hl := Density.lower h₀ hp hδ
  have hu := Density.upper h₀ h₁ hb hδ
  refine ⟨δ,hi,hδ,hl,hu,?_,?_⟩
  · intro he
    rw [he] at hl
    exact heq.mp (by linarith)
  intro h
  rw [heq.mpr h,sub_self,mul_zero] at hu
  have hk : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨0,h₀⟩)
  exact le_antisymm hi.2 (sub_nonpos.mp (nonpos_of_mul_nonpos_right hu (by positivity)))

end Axis

end FiberBound
