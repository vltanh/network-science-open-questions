module

public import SparseColours.Exponential
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

variable {L m : ℕ}

abbrev lengthAll (V : Type) [Fintype V] := (Fintype.card V).choose 2

lemma pair_twice (V : Type) [Fintype V] :
    Fintype.card (Pair V) = 2 * lengthAll V := by
  apply Nat.cast_injective (R:=ℝ)
  rw [pair_normalise,Nat.cast_mul,Nat.cast_ofNat,lengthAll,Nat.cast_choose_two]
  ring

def key (e : Pair V) : Finset V := {e.val.1,e.val.2}

def flipPair (e : Pair V) : Pair V :=
  ⟨(e.val.2,e.val.1),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,(ends e).symm⟩⟩

lemma flip_ne (e : Pair V) : e ≠ flipPair e := fun h =>
  ends e (congrArg (fun a : Pair V => a.val.1) h)

lemma same_key {e f : Pair V} : key e = key f ↔ e = f ∨ e = flipPair f := by
  constructor
  · intro h
    have h₁ : e.val.1 ∈ key f := h ▸ (by simp [key] : e.val.1 ∈ key e)
    have h₂ : e.val.2 ∈ key f := h ▸ (by simp [key] : e.val.2 ∈ key e)
    simp only [key,mem_insert,mem_singleton] at h₁ h₂
    have := ends e
    rcases h₁ with ha|ha <;> rcases h₂ with hb|hb
    · exact False.elim (this (ha.trans hb.symm))
    · exact Or.inl (Subtype.ext (Prod.ext ha hb))
    · exact Or.inr (Subtype.ext (Prod.ext ha hb))
    · exact False.elim (this (ha.trans hb.symm))
  · rintro (rfl|rfl)
    · rfl
    · exact pair_comm _ _

def unavailable (ω : Fresh V L) : Finset (Pair V) :=
  univ.biUnion fun i => {ω.val i,flipPair (ω.val i)}

lemma mem_unavailable (ω : Fresh V L) (e : Pair V) :
    e ∈ unavailable ω ↔ ∃ i, key e = key (ω.val i) := by
  simp [unavailable,same_key]

lemma unavailable_count (ω : Fresh V L) : (unavailable ω).card = 2 * L := by
  unfold unavailable
  rw [card_biUnion]
  · simp [card_pair (flip_ne _),Nat.mul_comm]
  · intro i _ k _ hik
    refine disjoint_left.mpr ?_
    intro e hi hk
    simp only [mem_insert,mem_singleton,← same_key] at hi hk
    exact hik (ω.property (hi.symm.trans hk))

abbrev Free (ω : Fresh V L) := {e : Pair V // e ∉ unavailable ω}

lemma free_count (ω : Fresh V L) : Fintype.card (Free ω) = 2 * lengthAll V - 2 * L := by
  have he : (univ.filter (fun e => e ∉ unavailable ω)) = univ \ unavailable ω := by
    ext e; simp
  unfold Free
  rw [Fintype.card_subtype,he,card_sdiff_of_subset (subset_univ _),
    card_univ,pair_twice,unavailable_count]


def initial (h : m ≤ L) (ω : Fresh V L) : Fresh V m :=
  ⟨fun i => ω.val (Fin.castLE h i), fun _ _ he => Fin.castLE_injective h (ω.property he)⟩

def extend (ω : Fresh V L) (e : Free ω) : Fresh V (L+1) :=
  ⟨Fin.snoc (α:=fun _ : Fin (L+1) => Pair V) ω.val e.val,by
    have h (i : Fin L) : key e.val ≠ key (ω.val i) := fun he =>
      e.property ((mem_unavailable ω _).mpr ⟨i,he⟩)
    intro i k
    change key (Fin.snoc (α:=fun _ : Fin (L+1) => Pair V) ω.val e.val i) = key (Fin.snoc (α:=fun _ : Fin (L+1) => Pair V) ω.val e.val k) → _
    cases i using Fin.lastCases <;> cases k using Fin.lastCases <;>
      simp only [Fin.snoc_last,Fin.snoc_castSucc]
    · exact fun _ => trivial
    · exact fun he => (h _ he).elim
    · exact fun he => (h _ he.symm).elim
    · exact fun he => congrArg Fin.castSucc (ω.property he)⟩

def shorten (ω : Fresh V (L+1)) := initial (Nat.le_succ L) ω

@[simp] lemma shorten_extend (ω : Fresh V L) (e : Free ω) :
    shorten (extend ω e) = ω := by
  apply Subtype.ext
  funext i
  exact Fin.snoc_castSucc (α:=fun _ : Fin (L+1) => Pair V) e.val ω.val i

def extendEquiv (V : Type) [Fintype V] (L : ℕ) :
    (Σ ω : Fresh V L, Free ω) ≃ Fresh V (L+1) := by
  refine Equiv.ofBijective (fun v => extend v.1 v.2) ⟨?_,?_⟩
  · rintro ⟨ω,e⟩ ⟨τ,a⟩ h
    have hw : ω = τ := by simpa using congrArg shorten h
    subst τ
    have ha := congrArg (fun w : Fresh V (L+1) => w.val (Fin.last L)) h
    have : e = a := Subtype.ext (by simpa [extend] using ha)
    subst a
    rfl
  · intro ω
    have he : ω.val (Fin.last L) ∉ unavailable (shorten ω) := by
      intro h
      obtain ⟨i,hi⟩ := (mem_unavailable _ _).mp h
      exact Fin.castSucc_ne_last i (ω.property hi.symm)
    refine ⟨⟨shorten ω,⟨ω.val (Fin.last L),he⟩⟩,Subtype.ext ?_⟩
    exact Fin.snoc_init_self ω.val

lemma fresh_step (V : Type) [Fintype V] (L : ℕ) :
    Fintype.card (Fresh V (L+1)) =
      Fintype.card (Fresh V L) * (2 * lengthAll V - 2 * L) := by
  rw [← Fintype.card_congr (extendEquiv V L),Fintype.card_sigma]
  simp only [free_count,sum_const,card_univ,smul_eq_mul]


lemma fresh_empty (V : Type) [Fintype V] : Fintype.card (Fresh V 0) = 1 := by
  let e : Fresh V 0 := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  exact Fintype.card_eq_one_iff.mpr ⟨e,fun y => Subtype.ext (funext fun i => Fin.elim0 i)⟩

lemma fresh_pos (h : L ≤ lengthAll V) : 0 < Fintype.card (Fresh V L) := by
  induction L with
  | zero => rw [fresh_empty]; norm_num
  | succ l ih =>
    rw [fresh_step]
    exact mul_pos (ih (by omega)) (by omega)

lemma avg_shorten (h : L < lengthAll V) (f : Fresh V L → ℝ) :
    avg (fun ω : Fresh V (L+1) => f (shorten ω)) = avg f := by
  have hs : ∑ ω : Fresh V (L+1), f (shorten ω) =
      ((2 * lengthAll V - 2 * L : ℕ):ℝ) * ∑ τ : Fresh V L, f τ := by
    rw [← Equiv.sum_comp (extendEquiv V L) (fun ω => f (shorten ω)),Fintype.sum_sigma]
    change (∑ ω : Fresh V L, ∑ e : Free ω, f (shorten (extend ω e))) = _
    simp only [shorten_extend,sum_const,card_univ,free_count,nsmul_eq_mul,mul_sum]
  rw [avg,avg,hs,fresh_step,Nat.cast_mul]
  have h₀ : 0 < ((2 * lengthAll V - 2 * L : ℕ):ℝ) :=
    Nat.cast_pos.mpr (by omega)
  field_simp

lemma avg_initial (h : m ≤ L) (hL : L ≤ lengthAll V) (f : Fresh V m → ℝ) :
    avg (fun ω : Fresh V L => f (initial h ω)) = avg f := by
  induction L, h using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    exact (avg_shorten (show l < lengthAll V from hL) (fun τ => f (initial hl τ))).trans
      (ih (by omega))

end SparseColours.Occ
