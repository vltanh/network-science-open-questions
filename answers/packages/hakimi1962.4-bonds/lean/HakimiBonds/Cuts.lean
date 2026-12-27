module

public import HakimiBonds.Matrix

@[expose] public section

open Finset
open scoped Classical

namespace HakimiBonds



/-- A parallel class, identified by its endpoints in increasing order. -/
abbrev Pair := ℕ × ℕ

def support (A : Adj) (V : Finset ℕ) : Finset Pair :=
  (V ×ˢ V).filter fun p => p.1 < p.2 ∧ 0 < A p.1 p.2

def cross (S : Finset ℕ) (p : Pair) : Prop := (p.1 ∈ S ↔ p.2 ∉ S)

noncomputable def cut (A : Adj) (V S : Finset ℕ) : Finset Pair :=
  (support A V).filter (cross S)

noncomputable def cuts (A : Adj) (V : Finset ℕ) : Finset (Finset Pair) :=
  V.powerset.image (cut A V)

/-- A deletion destroys connectivity across some formerly nonempty cut. -/
def Separates (A : Adj) (V : Finset ℕ) (C : Finset Pair) : Prop :=
  ∃ S ⊆ V, (cut A V S).Nonempty ∧ cut A V S ⊆ C

noncomputable def bonds (A : Adj) (V : Finset ℕ) : Finset (Finset Pair) :=
  (cuts A V).filter fun C => C.Nonempty ∧ ∀ D ∈ cuts A V, D.Nonempty → D ⊆ C → D = C

noncomputable def beta (A : Adj) (V : Finset ℕ) : ℕ := (bonds A V).card

variable {A B H : Adj} {V U W S T : Finset ℕ} {d : ℕ → ℕ} {x y m t : ℕ}
  {C D E : Finset Pair} {p : Pair}

@[simp] theorem mem_support :
    p ∈ support A V ↔ p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 < p.2 ∧ 0 < A p.1 p.2 := by
  simp [support,and_assoc]

@[simp] theorem mem_cut :
    p ∈ cut A V S ↔ p ∈ support A V ∧ cross S p := mem_filter

theorem cut_le (A : Adj) (V S : Finset ℕ) : cut A V S ⊆ support A V :=
  filter_subset ..

theorem mem_cuts : C ∈ cuts A V ↔ ∃ S ⊆ V, cut A V S = C := by
  simp [cuts]

theorem cut_mem (A : Adj) (h : S ⊆ V) : cut A V S ∈ cuts A V :=
  mem_cuts.mpr ⟨S,h,rfl⟩

theorem cut_compl (A : Adj) (V S : Finset ℕ) : cut A V (V \ S) = cut A V S := by
  ext p
  simp only [mem_cut,mem_support,cross,mem_sdiff]
  tauto

theorem cut_int (A : Adj) (V S : Finset ℕ) : cut A V (S ∩ V) = cut A V S := by
  ext p
  simp only [mem_cut,mem_support,cross,mem_inter]
  tauto

theorem cut_any (A : Adj) (V S : Finset ℕ) : cut A V S ∈ cuts A V :=
  mem_cuts.mpr ⟨_,inter_subset_right,cut_int ..⟩

theorem cut_subtract (h : D ∈ cuts A V) (h' : C ∈ cuts A V) (hs : D ⊆ C) :
    C \ D ∈ cuts A V := by
  obtain ⟨S,_,rfl⟩ := mem_cuts.mp h
  obtain ⟨T,_,rfl⟩ := mem_cuts.mp h'
  suffices cut A V T \ cut A V S = cut A V ((T \ S) ∪ (S \ T)) by
    rw [this]
    exact cut_any ..
  ext p
  have hp : p ∈ cut A V S → p ∈ cut A V T := fun he => hs he
  simp only [mem_sdiff,mem_cut,cross,mem_union] at hp ⊢
  tauto

theorem mem_bonds :
    C ∈ bonds A V ↔ C ∈ cuts A V ∧ C.Nonempty ∧
      ∀ D ∈ cuts A V, D.Nonempty → D ⊆ C → D = C := mem_filter

theorem bond_iff_minimal :
    C ∈ bonds A V ↔ Separates A V C ∧ ∀ D ⊆ C, Separates A V D → D = C := by
  constructor
  · intro h
    obtain ⟨e,hc,ht⟩ := mem_bonds.mp h
    obtain ⟨U,hu,rfl⟩ := mem_cuts.mp e
    refine ⟨⟨U,hu,hc,Subset.rfl⟩,?_⟩
    rintro D hs ⟨S,hS,h',hk⟩
    exact Subset.antisymm hs ((ht _ (cut_mem A hS) h' (hk.trans hs)) ▸ hk)
  rintro ⟨⟨S,hs,hp,hle⟩,he⟩
  have e := he _ hle ⟨S,hs,hp,Subset.rfl⟩
  refine mem_bonds.mpr ⟨e ▸ cut_mem A hs,e ▸ hp,?_⟩
  intro D hD hpD hleD
  obtain ⟨T,hT,rfl⟩ := mem_cuts.mp hD
  exact he _ hleD ⟨T,hT,hpD,Subset.rfl⟩

theorem bond_through (h : C ∈ cuts A V) (he : p ∈ C) :
    ∃ D ∈ bonds A V, D ⊆ C ∧ p ∈ D := by
  let X := (cuts A V).filter fun D => D ⊆ C ∧ p ∈ D
  obtain ⟨D,hD,hmin⟩ := X.exists_min_image card ⟨C,mem_filter.mpr ⟨h,Subset.rfl,he⟩⟩
  obtain ⟨hc,hs,hp⟩ := mem_filter.mp hD
  refine ⟨D,mem_bonds.mpr ⟨hc,⟨_,hp⟩,?_⟩,hs,hp⟩
  intro E hE hn hle
  by_cases hpe : p ∈ E
  · exact eq_of_subset_of_card_le hle (hmin E (mem_filter.mpr ⟨hE,hle.trans hs,hpe⟩))
  have hj := hmin (D \ E) (mem_filter.mpr
    ⟨cut_subtract hE hc hle,sdiff_subset.trans hs,mem_sdiff.mpr ⟨hp,hpe⟩⟩)
  rw [card_sdiff_of_subset hle] at hj
  have := card_le_card hle
  have := card_pos.mpr hn
  omega

theorem project_cut (h : support H V ⊆ support A V) (S : Finset ℕ) :
    cut A V S ∩ support H V = cut H V S := by
  ext p
  have hp : p ∈ support H V → p ∈ support A V := fun he => h he
  simp only [mem_inter,mem_cut]
  tauto

theorem beta_mono (h : support H V ⊆ support A V) : beta H V ≤ beta A V := by
  let f := fun D => D ∩ support H V
  suffices bonds H V ⊆ (bonds A V).image f from (card_le_card this).trans card_image_le
  intro C hC
  obtain ⟨hc,⟨p,hp⟩,ht⟩ := mem_bonds.mp hC
  obtain ⟨S,hs,rfl⟩ := mem_cuts.mp hc
  have ⟨hp',hp''⟩ := mem_cut.mp hp
  obtain ⟨D,hD,hsD,hpD⟩ := bond_through (cut_mem A hs) (mem_cut.mpr ⟨h hp',hp''⟩)
  refine mem_image.mpr ⟨D,hD,ht (f D) ?_ ⟨p,mem_inter.mpr ⟨hpD,hp'⟩⟩ ?_⟩
  · obtain ⟨T,hT,rfl⟩ := mem_cuts.mp (mem_bonds.mp hD).1
    exact mem_cuts.mpr ⟨T,hT,(project_cut h T).symm⟩
  intro e he
  have ⟨heD,heH⟩ := mem_inter.mp he
  exact mem_cut.mpr ⟨heH,(mem_cut.mp (hsD heD)).2⟩

end HakimiBonds
