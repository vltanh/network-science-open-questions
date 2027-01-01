module

public import CliqueSubdivisions.ShortRouterLabels
public import CliqueSubdivisions.BranchRank
public import CliqueSubdivisions.BranchWord

@[expose] public section

namespace CliqueSubdivisions.Short

open Finset Arms
open scoped BigOperators Classical

noncomputable section

open Simplicity Pivot

variable {s m B T J : ℕ}

lemma word_degree (v : Word s m) (π : Shuffle m) (S : Finset (Fin s)) (x : Fin s) :
    (nbr (Bare.wordGraph v π) S x).card ≤ freq v x := by
  let U := univ.filter fun i => v i = x
  have h : nbr (Bare.wordGraph v π) S x ⊆ U.image (fun i => v (mate π i)) := by
    intro y hy
    obtain ⟨_,i,hi,hj⟩ := (mem_filter.mp hy).2
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,hj⟩
  exact (card_le_card h).trans card_image_le

lemma word_supply (v : Word s m) (π : Shuffle m) (d : ℕ) :
    supply (Bare.wordGraph v π) d ≤ (heavy v d).card := by
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans (word_degree v π _ x)⟩

lemma word_hop (v : Word s m) (π : Shuffle m) (i : Slot m) :
    v i = v (mate π i) ∨ (Bare.wordGraph v π).Adj (v i) (v (mate π i)) := by
  by_cases he : v i = v (mate π i)
  · exact Or.inl he
  exact Or.inr ⟨he,i,rfl,rfl⟩

def portTag {d : Fin B → ℕ} (a : Bare.Branch.Port d) : Fin B × ℕ := (a.1,a.2.val)

theorem router (v : Word s m) (π : Shuffle m) {ρ : Fin B ↪ Fin s}
    {r : Bare.Branch.Port (freq v ∘ ρ) → Slot m}
    (hd : ∀ i, 3 ≤ freq v (ρ i))
    (hr : ∀ i : Fin B, ∀ d, i.val < (heavy v d).card → d ≤ freq v (ρ i))
    (he : ∀ a, v (r a) = ρ a.1) (hb : Arms.Branches B v r (Arms.branches v))
    (hg : Connected T J v r (mate π)) :
    Nonempty (Router (Bare.wordGraph v π) B (2*T+J+1)) := by
  obtain ⟨L,hL,hpair⟩ := bounded_labels (mate_mate π) (word_hop v π) hb.separate hg
  let d := freq v ∘ ρ
  refine ⟨⟨ρ,d,?_,fun x => (L x).map portTag,?_,?_⟩⟩
  · intro i t ht
    exact hr i t (ht.trans_le (word_supply v π t))
  · intro i
    let a : Bare.Branch.Port d := ⟨i,⟨0,(by exact lt_of_lt_of_le (by decide : 0 < 3) (hd i))⟩⟩
    have hh := hL a
    rw [he] at hh
    change L (ρ i) = none at hh
    rw [hh]
    rfl
  intro i j hij a b ha hb
  let x : Bare.Branch.Port d := ⟨i,⟨a,ha⟩⟩
  let y : Bare.Branch.Port d := ⟨j,⟨b,hb⟩⟩
  have hp := hpair x y (fun eq => hij (congrArg Sigma.fst eq))
  rw [he,he] at hp
  obtain ⟨p,hp'⟩ := hp.route (ρ.injective.ne hij)
  refine ⟨p,fun u hu => ?_⟩
  obtain ⟨hx,hy,hc⟩ := hp' u hu
  unfold Admit at hc
  simp only [Function.comp_apply,he] at hc
  rcases (hc.resolve_left hx).resolve_left hy with ha|hb
  · left
    rw [ha]
    rfl
  right
  rw [hb]
  rfl

end

end CliqueSubdivisions.Short
