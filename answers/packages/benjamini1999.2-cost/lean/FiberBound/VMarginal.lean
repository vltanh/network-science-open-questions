module

public import FiberBound.VSampling
public import FiberBound.VDensity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

namespace Marginal

/-- Companion Theorem 2 `thm:marginalExact`.
The compact projection of the balanced program equals the closures of both pattern sets. -/
theorem marginalExact {A H I G : Type} [Fintype A] [Fintype H] [Fintype I] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (q : I → G) (B : Window A) (hb : covers R B)
    (T : H → I → Slot B H) (hT : table e q T) :
    IsCompact (program T) ∧ closure (finiteLaws e q) = program T ∧
      closure (laws e q) = program T := by
  have h₁ := closure_mono (uniform_sub e q)
  have h₂ := closure_minimal (laws_sub he hT) (compact T).isClosed
  have h₃ := dense_projection T (approximate he hb hT)
  exact ⟨compact T,Set.Subset.antisymm (h₁.trans h₂) h₃,
    Set.Subset.antisymm h₂ (h₃.trans h₁)⟩

/-- Companion Corollary 3 `cor:signedOptimum`.
A signed rational test has a rational maximum on the projection and the same supremum for both law classes. -/
theorem signedOptimum {A H I G : Type} [Fintype A] [Fintype H] [Fintype I] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (q : I → G) (B : Window A) (hb : covers R B)
    (T : H → I → Slot B H) (hT : table e q T) (c : Shape I → ℚ) :
    ∃ (b : ℚ) (w : Tag B H → ℚ) (p : A → Tag B H → Tag B H → ℚ),
      balanced (fun s => (w s:ℝ)) (fun a s t => (p a s t:ℝ)) ∧
      (b:ℝ) = ∑ o, (c o:ℝ) * readout T (fun s => w s) o ∧
      IsGreatest (payoffs c (program T)) b ∧ IsLUB (payoffs c (finiteLaws e q)) b ∧
      IsLUB (payoffs c (laws e q)) b := by
  have hne : (finiteLaws e q).Nonempty := by
    let C := fun (_ : Unit) (v : Site A H) => ({v} : Finset _)
    let d := fun o => (∑ ω, if pattern (e ∘ q) (C ω) = o then (1:ℝ) else 0) /
      Fintype.card Unit
    refine ⟨d,Unit,inferInstance,C,inferInstance,?_,?_,by intro o;unfold d;congr!⟩
    · intro _
      simp [cells,C]
    · exact fun _ => ⟨Equiv.refl _,by simp [C]⟩
  obtain ⟨_,hp,hl⟩ := marginalExact R e S he q B hb T hT
  have hn := (hne.mono (uniform_sub e q)).mono (laws_sub he hT)
  obtain ⟨b,w,p,hb,hv,hg⟩ := rat_max T c hn
  refine ⟨b,w,p,hb,hv,hg,closure_sup c ?_,closure_sup c ?_⟩
  · rw [hp];exact hg
  · rw [hl];exact hg

end Marginal

end Virtual

end FiberBound
