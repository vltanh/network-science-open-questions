module

public import LastCycles.Packs

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}

lemma extension_count (G : Graph V) (r l : ℕ) :
    #(((packs r l G) ×ˢ (roots l G)).filter fun p => avoids p.1 p.2) ≤
      #(packs (r+1) l G) := by
  let s := ((packs r l G) ×ˢ (roots l G)).filter fun p => avoids p.1 p.2
  let e : ↥s → ↥(packs (r+1) l G) := fun p => by
    obtain ⟨h,hp⟩ := mem_filter.mp p.property
    exact ⟨extend p.val.1 p.val.2 hp,extend_fits _ _ _ (mem_product.mp h).1 (mem_product.mp h).2⟩
  apply card_le_card_of_injective (f:=e)
  intro a b he
  apply Subtype.ext
  apply Prod.ext
  · apply Function.Embedding.ext
    rintro ⟨i,j⟩
    exact congrArg (fun p : ↥(packs (r+1) l G) => p.val (i.succ,j)) he
  apply Function.Embedding.ext
  intro j
  exact congrArg (fun p : ↥(packs (r+1) l G) => p.val (0,j)) he

lemma conflict_count (hg : Valid d univ G) (f : Layout V r l) :
    #((roots l G).filter fun g => ¬ avoids f g) ≤ (r*l)*(l*d^l) := by
  refine (card_le_card (t:=univ.biUnion fun u : Slot r l => touches l G (f u)) ?_).trans
    (card_biUnion_le.trans ?_)
  · intro g h
    obtain ⟨hg',ha⟩ := mem_filter.mp h
    unfold avoids at ha
    push Not at ha
    obtain ⟨i,u,h⟩ := ha
    exact mem_biUnion.mpr ⟨u,mem_univ _,h ▸ touches_add hg' i⟩
  refine (sum_le_sum fun u _ => touches_bound hg l (f u)).trans ?_
  simp [Slot]

lemma packing_step (hg : Valid d univ G) (r l : ℕ) :
    #(packs r l G) * #(roots l G) ≤
      #(packs (r+1) l G) + #(packs r l G) * ((r*l)*(l*d^l)) := by
  have h := extension_count G r l
  rw [← card_product,← card_filter_add_card_filter_not
    (p:=fun p : Layout V r l × (Fin l ↪ V) => avoids p.1 p.2)]
  apply Nat.add_le_add h
  have hcard {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
      #(s.filter p) = ∑ a ∈ s, if p a then (1:ℕ) else 0 := by simp
  rw [hcard, sum_product]
  simp only [sum_boole,Nat.cast_id]
  refine (sum_le_sum fun f _ => conflict_count hg f).trans ?_
  simp

lemma packing_large (hg : Valid d univ G) (r l : ℕ)
    (h : 2*((r*l)*(l*d^l)) ≤ #(roots l G)) :
    #(roots l G)^r ≤ 2^r * #(packs r l G) := by
  induction r with
  | zero =>
    rw [pow_zero,pow_zero,one_mul]
    apply card_pos.mpr
    let f : Layout V 0 l := ⟨fun x => Fin.elim0 x.1,fun u _ _ => Fin.elim0 u.1⟩
    exact ⟨f,fits_iff.mpr (fun w => Fin.elim0 w.1)⟩
  | succ r ih =>
    have hh : 2*((r*l)*(l*d^l)) ≤ #(roots l G) := le_trans (by gcongr; omega) h
    have ha := packing_step hg r l
    have hb := Nat.mul_le_mul_left (#(packs r l G)) hh
    rw [← mul_assoc,mul_comm _ 2,mul_assoc] at hb
    rw [pow_succ,pow_succ,mul_assoc]
    refine le_trans (Nat.mul_le_mul_right _ (ih hh)) ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

def crowd (d l r : ℕ) : ℝ := ((2*((r*l)*(l*d^l)) : ℕ):ℝ)^r

lemma crowd_nonneg (d l r : ℕ) : 0 ≤ crowd d l r := by unfold crowd; positivity

lemma cycles_packing (hg : Valid d univ G) (l r : ℕ) :
    cycles l G ^ r ≤ crowd d l r + 2^r * (#(packs r l G):ℝ) := by
  apply (pow_le_pow_left₀ (cycles_nonneg l G) (cycles_le_roots l G) r).trans
  rcases le_total (2*((r*l)*(l*d^l))) (#(roots l G)) with h|h
  · exact le_add_of_nonneg_of_le (crowd_nonneg d l r) (by exact_mod_cast packing_large hg r l h)
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) r

end LastCycles
