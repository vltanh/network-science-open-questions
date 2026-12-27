module

public import BalancedExchange.RowMinimum

@[expose] public section
open Finset
namespace BalancedExchange

open Sum
variable {q m n : ℕ} {x y : Layout q m n} {i j : Fin q}

def mergedLabels (x : Layout q m n) : Finset (RowLabels q m) :=
  univ.image fun i => x (inr (first i))

theorem merged_count (ok : obeys x) : #(mergedLabels x) = q := by
  have inj : Function.Injective (fun i => x (inr (first i))) :=
    fun _ _ eq => ok.1 _ _ eq
  rw [mergedLabels, card_image_of_injective _ inj, card_fin]

theorem merged_members (all : ∀ i, merged x i) (e : Couple q) :
    x (inr e) ∈ mergedLabels x := by
  refine mem_image.mpr ⟨e.1, mem_univ _, ?_⟩
  rcases e with ⟨i,_|_⟩
  · rfl
  · exact all i

def FreeSet (S : Finset (Workers q m n)) : Prop :=
  ∀ i, Disjoint S (tokens m n i)

def LevelLoad (x : Layout q m n) (S : Finset (Workers q m n)) (j : ℕ) : Prop :=
  ∀ l, #(S ∩ block (x ∘ inl) l) = if l ∈ mergedLabels x then 0 else j

theorem merged_load {S : Finset (Workers q m n)} {L : Finset (Finset (Workers q m n))}
    {w : Workers q m n ⊕ Couple q → Workers q m n ⊕ Couple q → ℝ} {t : ℕ}
    (sym : ∀ u v, w u v = w v u)
    (rep : Represents (fun u v : Workers q m n => w (.inl u) (.inl v)) (fun _ => 0) L (fun _ => 1))
    (lam : Hierarchy L) (bal : Balanced x n) (ok : obeys x) (all : ∀ i, merged x i)
    (opt : ∀ y : Layout q m n, Balanced y n → cut w x ≤ cut w y) (hs : S ∈ L)
    (away : FreeSet S) (sz : #S = (m+q)*t) : LevelLoad x S t := by
  have out (v : Workers q m n) (hv : v ∈ S) : x (inl v) ∉ mergedLabels x := by
    intro hit
    obtain ⟨i, _, eq⟩ := mem_image.mp hit
    have mem : v ∈ block (x ∘ inl) (x (inr (first i))) := in_block.mpr eq.symm
    rw [merge_block ok bal (all i)] at mem
    exact disjoint_left.mp (away i) hv mem
  intro l
  split
  next h =>
    rw [show S ∩ block (x ∘ inl) l = ∅ from
      eq_empty_of_forall_notMem (by
        intro v hv
        obtain ⟨a, b⟩ := mem_inter.mp hv
        have eq : x (inl v) = l := by rw [in_block] at b; exact b
        exact out v a (eq ▸ h)), card_empty]
  next h =>
    refine optimal_fill sym rep lam bal opt (merged_members all) hs out ?_ l h
    rw [sz, row_count, merged_count ok, show 2*q+m-q=m+q by omega]

end BalancedExchange
