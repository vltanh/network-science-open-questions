module

public import LastCycles.Slices

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}
variable {L : List ℕ} {S : ℝ} {p : Fin l ↪ V}
open Filter Topology
variable {A : Type} [Fintype A] {m k : ℕ} {q : Fin m ↪ V} {f : A ↪ V}
  {E : Finset (V × V)} {T : Finset V}

def attach (p : Fin l ↪ V) (f : A ↪ V) (h : ¬cross p f) : (Fin l ⊕ A) ↪ V where
  toFun := Sum.elim p f
  inj' := by
    rintro (a|b) (x|y) he
    · exact congrArg Sum.inl (p.injective he)
    · exact (h (cross_iff.mpr ⟨a,y,he⟩)).elim
    · exact (h (cross_iff.mpr ⟨x,b,he.symm⟩)).elim
    exact congrArg Sum.inr (f.injective he)

lemma placement_bijection (l : ℕ) (L : List ℕ) (G : Graph V) :
    #(placements (rings (l::L)) G) =
      #((placements (rings L) G).sigma (fun f => free l G f)) := by
  let head := fun f : Nodes (l::L) ↪ V => leftMap (A:=Fin l) (B:=Nodes L) f
  let tail := fun f : Nodes (l::L) ↪ V => rightMap (A:=Fin l) (B:=Nodes L) f
  refine card_bij (fun f _ => ⟨tail f,head f⟩) ?_ ?_ ?_
  · intro f hf
    obtain ⟨h₁,h₂⟩ := (slice_status f G).mp hf
    refine mem_sigma.mpr ⟨h₂,free_iff.mpr ⟨h₁,?_⟩⟩
    intro h
    obtain ⟨i,a,ha⟩ := cross_iff.mp h
    have e : (Sum.inl i : Fin l ⊕ Nodes L) = Sum.inr a := f.injective ha
    cases e
  · intro f _ g _ h
    obtain ⟨ht,hh⟩ := Sigma.mk.inj h
    have he : head f = head g := eq_of_heq hh
    refine Function.Embedding.ext ?_
    intro i
    change Fin l ⊕ Nodes L at i
    cases i with
    | inl i => exact congrArg (fun z : Fin l ↪ V => z i) he
    | inr i => exact congrArg (fun z : Nodes L ↪ V => z i) ht
  rintro ⟨f,p⟩ h
  obtain ⟨hf,hp⟩ := mem_sigma.mp h
  obtain ⟨ha,hb⟩ := free_iff.mp hp
  refine ⟨attach p f hb,(slice_status _ _).mpr ⟨ha,hf⟩,?_⟩
  rfl

lemma placed_cons (l : ℕ) (L : List ℕ) (G : Graph V) :
    placed (rings (l::L)) G =
      ∑ f ∈ placements (rings L) G, (#(free l G f):ℝ) := by
  rw [placed,placement_bijection,card_sigma,Nat.cast_sum]

lemma placed_nil (G : Graph V) : placed (rings []) G = 1 := by
  have h : placements (rings []) G = univ :=
    filter_true_of_mem fun _ _ e he => (notMem_empty e he).elim
  rw [placed,h,card_univ,Fintype.card_embedding_eq,rings_size,rings,
    card_empty,Nat.descFactorial_zero,Nat.cast_one]

lemma plant_nil (G : Graph V) : plant [] G = 1 := by simp [plant,placed_nil]

lemma plant_nonneg (L : List ℕ) (G : Graph V) : 0 ≤ plant L G := by
  rw [plant]
  apply div_nonneg (Nat.cast_nonneg _)
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.map_cons,List.prod_cons]
    exact mul_nonneg (by unfold rootFactor; positivity) ih

lemma plant_upper (hl : validList L) (G : Graph V) :
    plant L G ≤ (L.map (fun l => cycles l G)).prod := by
  induction L with
  | nil => simp [plant_nil]
  | cons l L ih =>
    obtain ⟨hl₁,hl₂⟩ := valid_cons.mp hl
    rw [List.map_cons,List.prod_cons]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hl₂) (cycles_nonneg l G))
    have h (f : Nodes L ↪ V) (_ : f ∈ placements (rings L) G) :
        (#(free l G f):ℝ) ≤ #(roots l G) := by
      unfold free; exact_mod_cast card_le_card sdiff_subset
    rw [plant,placed_cons,List.map_cons,List.prod_cons,plant,cycles,div_mul_div_comm]
    apply div_le_div_of_nonneg_right _ (mul_pos (factor_pos hl₁) (roots_factor_pos hl₂)).le
    refine (sum_le_sum h).trans ?_
    rw [sum_const,nsmul_eq_mul,placed,mul_comm]

lemma plant_exact (hs : Simple G) (hg : thin (2*k) G) (hl : validList L) (hk : limited k L) :
    plant L G = factorialProduct G L := by
  induction L with
  | nil => exact plant_nil G
  | cons l L ih =>
    obtain ⟨hl₁,hl₂⟩ := valid_cons.mp hl
    obtain ⟨hk₁,hk₂⟩ := limited_cons.mp hk
    have h (f : Nodes L ↪ V) (hf : f ∈ placements (rings L) G) :=
      free_count hs hg hl₂ hk₂ hl₁ hk₁ hf
    rw [plant,placed_cons,sum_congr rfl h,sum_const,nsmul_eq_mul,
      List.map_cons,List.prod_cons,factorialProduct,← ih hl₂ hk₂,plant,placed]
    have h₁ := factor_pos hl₁
    have h₂ := roots_factor_pos hl₂
    field_simp

end LastCycles
