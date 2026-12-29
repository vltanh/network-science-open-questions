module

public import LastCycles.Defs
public import LateClique.Run

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}

open scoped Fin.NatCast in
lemma cycle_induction (P : Fin l → Prop) (i : Fin l) (hi : P i)
    (h : ∀ j, P j → P (finRotate l j)) (j : Fin l) : P j := by
  have : NeZero l := i.neZero
  have hu (s : ℕ) : P (i + (s:Fin l)) := by
    induction s with
    | zero => simpa using hi
    | succ s ih =>
      have hs : ((s+1:ℕ):Fin l) = (s:Fin l) + 1 := by
        apply Fin.ext
        rw [Fin.val_natCast,Fin.val_add,Fin.val_natCast,Fin.val_one', Nat.add_mod_mod,Nat.mod_add_mod]
      simpa only [finRotate_apply,hs,add_assoc] using h _ ih
  simpa only [Fin.cast_val_eq_self,add_sub_cancel] using hu (j-i).val

def through (i : Fin l) (G : Graph V) (v : V) :=
  (roots l G).filter fun f => f i = v

lemma root_edge {f : Fin l ↪ V} (hf : f ∈ roots l G) (i : Fin l) :
    G (f i) (f (finRotate l i)) := (mem_filter.mp hf).2 i

lemma through_bound (hg : Valid d univ G) (i : Fin l) (v : V) :
    #(through i G v) ≤ d^l := by
  have h (x : V) : Nonempty (↥(neighbors G x) ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin,Fintype.card_coe]
      exact hg.bound x)
  let code (x : V) := Classical.choice (h x)
  have recover {x y a b : V} (ha : a ∈ neighbors G x) (hb : b ∈ neighbors G y)
      (hxy : x = y) (he : code x ⟨a, ha⟩ = code y ⟨b, hb⟩) : a = b := by
    subst y
    exact congrArg Subtype.val ((code _).injective he)
  let g (f : ↥(through i G v)) (j : Fin l) :=
    code (f.val j) ⟨f.val (finRotate l j),mem_filter.mpr
      ⟨mem_univ _,root_edge (mem_filter.mp f.property).1 j⟩⟩
  have hi : Function.Injective g := by
    intro f₁ f₂ he
    apply Subtype.ext
    apply Function.Embedding.ext
    refine cycle_induction _ i ((mem_filter.mp f₁.property).2.trans
      (mem_filter.mp f₂.property).2.symm) ?_
    intro j hj
    have hh := congrFun he j
    unfold g at hh
    exact recover _ _ hj hh
  simpa using Fintype.card_le_of_injective g hi

def touches (l : ℕ) (G : Graph V) (v : V) :=
  univ.biUnion fun i : Fin l => through i G v

lemma touches_add {f : Fin l ↪ V} (hf : f ∈ roots l G) (i : Fin l) :
    f ∈ touches l G (f i) :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hf,rfl⟩⟩

lemma touches_bound (hg : Valid d univ G) (l : ℕ) (v : V) :
    #(touches l G v) ≤ l*d^l := by
  exact card_biUnion_le.trans ((sum_le_sum (s:=univ) fun i _ =>
    through_bound hg i v).trans (by simp))

lemma roots_mono (l : ℕ) (hj : ∀ v w, G v w → J v w) : roots l G ⊆ roots l J := by
  intro f hf
  exact mem_filter.mpr ⟨mem_univ _,fun j => hj _ _ (root_edge hf j)⟩

lemma cycles_mono (l : ℕ) (hj : ∀ v w, G v w → J v w) : cycles l G ≤ cycles l J :=
  div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (roots_mono l hj)) (by positivity)

lemma roots_link (l : ℕ) (h : Valid d univ (link G v w)) :
    #(roots l (link G v w)) ≤ #(roots l G) + l*d^l := by
  refine le_trans (b:=#(roots l G ∪ touches l (link G v w) v))
    (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add_left (touches_bound h _ _) _))
  intro f hf
  by_cases hh : f ∈ touches l (link G v w) v
  · exact mem_union.mpr (Or.inr hh)
  refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,?_⟩))
  intro i
  rcases root_edge hf i with hp|⟨h₁,_⟩|⟨_,h₂⟩
  · exact hp
  · exact (hh (h₁ ▸ touches_add hf i)).elim
  exact (hh (h₂ ▸ touches_add hf (finRotate l i))).elim

lemma cycles_nonneg (l : ℕ) (G : Graph V) : 0 ≤ cycles l G := by unfold cycles; positivity

lemma cycles_le_roots (l : ℕ) (G : Graph V) : cycles l G ≤ (#(roots l G):ℝ) := by
  by_cases hl : l = 0
  · simp [cycles,hl]
  exact div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ 2*l))

def cap (d l : ℕ) : ℝ := (l:ℝ)*d^l

lemma cap_nonneg (d l : ℕ) : 0 ≤ cap d l := by unfold cap; positivity

lemma cycles_link (l : ℕ) (h : Valid d univ (link G v w)) :
    cycles l (link G v w) ≤ cycles l G + cap d l := by
  unfold cycles cap
  have hp : (#(roots l (link G v w)):ℝ) ≤ #(roots l G) + (l:ℝ)*d^l := by
    exact_mod_cast roots_link l h
  refine (div_le_div_of_nonneg_right hp (by positivity : 0 ≤ ((2*l:ℕ):ℝ))).trans ?_
  rw [add_div]
  apply add_le_add le_rfl
  by_cases hl : l = 0
  · simp [hl]
  exact div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ 2*l))

end LastCycles
