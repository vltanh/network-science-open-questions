module

public import FiberBound.AxisDirections
public import FiberBound.Tree

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

variable {A : Finset ℕ}

lemma mem_jumps {x : Words} :
    x ∈ jumps A ↔ ∃ i ∈ A, ∃ j ∈ A, ∃ d, jump i j d = x := by
  simp [jumps,Prod.exists, and_assoc]

lemma jump_mem {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (d : Bool) :
    jump i j d ∈ jumps A := mem_jumps.mpr ⟨_,hi,_,hj,d,rfl⟩

lemma jumps_inv {x : Words} (hx : x ∈ jumps A) : x⁻¹ ∈ jumps A := by
  obtain ⟨i,hi,j,hj,d,rfl⟩ := mem_jumps.mp hx
  rw [jump_inv]
  exact jump_mem hj hi _

lemma gcd_mem (B : Subgroup Words) (S : Finset ℕ)
    (hm : ∀ i ∈ S, horiz^i ∈ B) : horiz^(S.gcd id) ∈ B := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T _ ih =>
    have hi := hm i (mem_insert_self _ _)
    have ht := ih (fun j hj => hm j (mem_insert_of_mem hj))
    rw [gcd_insert]
    change horiz^(Nat.gcd i (T.gcd id)) ∈ B
    rw [←zpow_natCast,Nat.gcd_eq_gcd_ab,zpow_add,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast]
    exact B.mul_mem (B.zpow_mem hi _) (B.zpow_mem ht _)

lemma generate (h₀ : 0 ∈ A) (h₁ : A.gcd id = 1) :
    Subgroup.closure (jumps A : Set Words) = ⊤ := by
  let B := Subgroup.closure (jumps A : Set Words)
  have hb : vert true ∈ B := by
    have h : jump 0 0 true ∈ B := Subgroup.subset_closure (jump_mem h₀ h₀ _)
    simpa [jump] using h
  have ha : horiz ∈ B := by
    have h : ∀ j ∈ A, horiz^j ∈ B := by
      intro j hj
      have hm : jump 0 j true ∈ B := Subgroup.subset_closure (jump_mem h₀ hj _)
      simpa [jump,-vert_inv] using B.mul_mem hm (B.inv_mem hb)
    simpa [h₁] using gcd_mem B A h
  apply top_unique
  rw [← FreeGroup.closure_range_of Bool]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨d,rfl⟩
  cases d
  · exact ha
  · exact hb

lemma jump_count (A : Finset ℕ) : (jumps A).card = 2*A.card^2 := by
  unfold jumps
  rw [card_image_of_injective]
  · simp [card_product,pow_two,mul_comm]
  rintro ⟨⟨i,j⟩,d⟩ ⟨⟨m,n⟩,e⟩ h
  obtain ⟨rfl,rfl,rfl⟩ := jump_inj h
  rfl

lemma frame_shift (x : Words) : move frame x⁻¹ = shift x := by
  ext v
  · rw [move_apply]
    change (x⁻¹ * v.1⁻¹)⁻¹ = v.1*x
    simp

/-- Companion Lemma 19 `lem:axisGraph`.
Signed jumps for primitive offsets generate the free group and give degree 2k². -/
theorem axisGraph (A : Finset ℕ) (h₀ : 0 ∈ A) (h₁ : A.gcd id = 1) :
    Virtual.treeChart (adjacent A) frame (jumps A) ∧
    (jumps A).card = 2*A.card^2 := by
  refine ⟨⟨⟨?_, fun _ => jumps_inv, generate h₀ h₁,?_⟩,fun x => ⟨_,frame_shift x⟩⟩,jump_count A⟩
  · intro h
    obtain ⟨i,_,j,_,d,he⟩ := mem_jumps.mp h
    exact jump_ne i j d he
  intro x y
  change y⁻¹ * (x⁻¹)⁻¹ ∈ jumps A ↔ x⁻¹ * y ∈ jumps A
  rw [←mul_inv_rev]
  exact ⟨fun h => by simpa using jumps_inv h, jumps_inv⟩

end Axis

end FiberBound
