module

public import SparseColours.FixedBlockDefs
public import SparseColours.Extension
public import Mathlib.Data.Fintype.Perm

/-! Orders and orientations of the edges of a fixed simple graph. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Fixed

open Occ

variable {V : Type} [Fintype V] {t : ℕ} {E : Finset (Finset V)}

private def orient (e : Pair V) (b : Bool) : Pair V :=
  if b then flipPair e else e

private lemma orient_key (e : Pair V) (b : Bool) : key (orient e b) = key e := by
  cases b
  · rfl
  · exact same_key.mpr (Or.inr rfl)

private lemma orient_injective (e : Pair V) : Function.Injective (orient e) := by
  intro b c h
  cases b <;> cases c
  · rfl
  · exact (flip_ne e h).elim
  · exact (flip_ne e h.symm).elim
  · rfl

private lemma orient_exists {e p : Pair V} (h : key e = key p) :
    ∃ b, orient p b = e := by
  rcases same_key.mp h with he|he
  · exact ⟨false,he.symm⟩
  · exact ⟨true,he.symm⟩

/-- A reference orientation for each edge identifies words on the edge set
with an ordering and a binary choice in each position. -/
private def orderEquiv (f : E → Pair V) (hf : ∀ e, key (f e) = e.val) :
    ((Fin t → Bool) × (Fin t ≃ E)) ≃ {ω : Fresh V t // keys ω = E} := by
  let word (b : Fin t → Bool) (σ : Fin t ≃ E) (i : Fin t) := orient (f (σ i)) (b i)
  have hk (b : Fin t → Bool) (σ : Fin t ≃ E) (i : Fin t) :
      key (word b σ i) = (σ i).val := (orient_key _ _).trans (hf _)
  have hi (b : Fin t → Bool) (σ : Fin t ≃ E) :
      Function.Injective (fun i => key (word b σ i)) := by
    intro i j h
    exact σ.injective (Subtype.ext (((hk b σ i).symm.trans h).trans (hk b σ j)))
  have he (b : Fin t → Bool) (σ : Fin t ≃ E) :
      keys (⟨word b σ,hi b σ⟩ : Fresh V t) = E := by
    ext e
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      change key (word b σ i) ∈ E
      rw [hk]
      exact (σ i).property
    · intro h
      obtain ⟨i,hi'⟩ := σ.surjective ⟨e,h⟩
      exact mem_image.mpr ⟨i,mem_univ _,(hk b σ i).trans (congrArg Subtype.val hi')⟩
  refine Equiv.ofBijective (fun p => ⟨⟨word p.1 p.2,hi _ _⟩,he _ _⟩) ⟨?_,?_⟩
  · rintro ⟨b,σ⟩ ⟨c,τ⟩ h
    have hp (i : Fin t) : word b σ i = word c τ i :=
      congrArg (fun w : {ω : Fresh V t // keys ω = E} => w.val.val i) h
    have : σ = τ := Equiv.ext fun i =>
      Subtype.ext (((hk b σ i).symm.trans (congrArg key (hp i))).trans (hk c τ i))
    subst τ
    exact Prod.ext (funext fun i => orient_injective _ (hp i)) rfl
  · rintro ⟨ω,hω⟩
    have hm (i : Fin t) : key (ω.val i) ∈ E := by
      rw [← hω]
      exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    let order : Fin t → E := fun i => ⟨key (ω.val i),hm i⟩
    have ho : Function.Bijective order := by
      refine ⟨fun _ _ h => ω.property (congrArg Subtype.val h),?_⟩
      rintro ⟨e,he'⟩
      rw [← hω] at he'
      obtain ⟨i,_,hi'⟩ := mem_image.mp he'
      exact ⟨i,Subtype.ext hi'⟩
    let σ := Equiv.ofBijective order ho
    have hp (i : Fin t) : key (ω.val i) = key (f (σ i)) := (hf (σ i)).symm
    choose b hb using fun i => orient_exists (hp i)
    exact ⟨(b,σ),Subtype.ext (Subtype.ext (funext hb))⟩

private lemma reference_pair {e : Finset V} (he : e.card = 2) :
    ∃ p : Pair V, key p = e := by
  obtain ⟨x,y,hxy,h⟩ := card_eq_two.mp he
  exact ⟨⟨(x,y),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hxy⟩⟩,h.symm⟩

/-- Every fixed set of distinct edges is realised by the same number of
simple words, including the empty word for the empty edge set. -/
theorem keys_count (n t : ℕ) (E : Finset (Finset (Fin n)))
    (hv : ∀ e ∈ E, e.card = 2) (ht : E.card = t) :
    (univ.filter fun ω : Fresh (Fin n) t => keys ω = E).card =
      2^t * t.factorial := by
  choose f hf using fun e : E => reference_pair (hv e e.property)
  let σ : Fin t ≃ E := (Fintype.equivFinOfCardEq ((Fintype.card_coe E).trans ht)).symm
  rw [← Fintype.card_subtype,← Fintype.card_congr (orderEquiv (t:=t) f hf)]
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_equiv σ,
    Fintype.card_fin]

end SparseColours.Fixed
