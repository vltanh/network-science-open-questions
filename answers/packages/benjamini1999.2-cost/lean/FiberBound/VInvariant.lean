module

public import FiberBound.VFinite
public import FiberBound.VEstimate
public import FiberBound.Four

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

lemma periodic_nonempty {A H G : Type} [Group G] (R : Site A H → Site A H → Prop)
    (e : G ≃ Site A H) : (periodic R e).Nonempty := by
  let C := fun (_ : Unit) (v : Site A H) => ({v} : Finset _)
  refine ⟨_,Unit,inferInstance,C,inferInstance,?_,?_,rfl⟩
  · intro _
    simp [cells,C]
  · exact fun _ => ⟨Equiv.refl _,by simp [C]⟩

/-- Companion Proposition 11 `prop:invariantExact`.
The rational maximum of the tag program equals the periodic, partition and bond suprema. -/
theorem invariantExact {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (B : Window A) (hb : covers R B) :
    ∃ (b : ℚ) (w : Tag B H → ℚ) (p : A → Tag B H → Tag B H → ℚ),
      balanced (fun s => (w s:ℝ)) (fun a s t => (p a s t:ℝ)) ∧
      (b:ℝ) = value R (B := B) (fun s => w s) ∧ IsGreatest (invariantProgram R B) b ∧
      IsLUB (periodic R e) b ∧ IsLUB (lawScores R e) b ∧ IsLUB (bondScores R e S) b := by
  have h₁ : periodic R e ⊆ lawScores R e := Period.lists_sub e
  have h₂ := tagFrequencies R e S he B hb
  have hn := (periodic_nonempty R e).mono (Set.Subset.trans h₁ h₂)
  obtain ⟨b,w,p,hp,hb',hg⟩ := LP.rational_law R B hn
  have hper : IsLUB (periodic R e) (b : ℝ) := by
    refine ⟨fun x hx => hg.2 (h₂ (h₁ hx)),?_⟩
    intro t ht
    by_contra! h
    obtain ⟨z,hz,hl⟩ := phaseCut R e S he B hb w p hp ((b:ℝ)-t) (sub_pos.mpr h)
    rw [← hb',sub_sub_cancel] at hl
    exact hl.not_ge (ht hz)
  have hcell : IsLUB (lawScores R e) (b : ℝ) :=
    ⟨fun _ hx => hg.2 (h₂ hx),fun t ht => hper.2 (fun _ hx => ht (h₁ hx))⟩
  let _ : Countable (FreeGroup A) := Virtual.Tree.countable
  exact ⟨b,w,p,hp,hb',hg,hper,hcell,bond_lub he.1 hcell⟩

/-- Companion Theorem 1 `thm:virtuallyFree`.
Given a free subgroup and a transversal, finite programs determine both thresholds. -/
theorem virtuallyFree {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (u : FreeGroup A →* G) (g : H → G)
    (hg : Function.Bijective (fun v : Site A H => u v.1 * g v.2))
    (S : Finset G) (hs : 1 ∉ S) (hi : ∀ x ∈ S, x⁻¹ ∈ S)
    (ht : Subgroup.closure (S : Set G) = ⊤) :
    ∃ (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (B : Window A) (a b : ℚ),
      (∀ x j, e.symm (x,j) = u x⁻¹ * g j) ∧ treeChart R e S ∧ covers R B ∧
      IsLeast (finiteProgram R B) a ∧ IsGreatest (invariantProgram R B) b ∧
      IsGLB (boundaryRatios e S) (S.card-(a:ℝ)) ∧ IsLUB (finiteScores R) a ∧
      IsLUB (periodic R e) b ∧ IsLUB (bondScores R e S) b := by
  let i := Equiv.prodCongr (Equiv.inv (FreeGroup A)) (Equiv.refl H)
  let e := (i.trans (Equiv.ofBijective _ hg)).symm
  have hx (x j) : e.symm (x,j) = u x⁻¹ * g j := rfl
  let R := fun v w => (e.symm v)⁻¹ * e.symm w ∈ S
  have he : treeChart R e S := by
    refine ⟨⟨hs,hi,ht,?_⟩,?_⟩
    · simp [R]
    intro x
    refine ⟨u x⁻¹,Equiv.ext ?_⟩
    rintro ⟨z,j⟩
    apply e.symm.injective
    rw [move_apply,Equiv.symm_apply_apply,hx,shift_apply,hx]
    simp [mul_assoc]
  obtain ⟨B,hB⟩ := windowExists R e S he
  obtain ⟨a,_,_,hl,hf,ha⟩ := finiteExact R e S he B hB
  obtain ⟨b,_,_,_,_,hmax,hper,_,hb⟩ := invariantExact R e S he B hB
  exact ⟨R,e,B,a,b,hx,he,hB,hl,hmax,ha,hf,hper,hb⟩

end Virtual

end FiberBound
