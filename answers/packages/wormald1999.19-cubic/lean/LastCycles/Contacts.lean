module

public import LastCycles.Products

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}
variable {T U : Stamps V y}
  {b c : Graph V → Stamps V y → ℝ}
variable {f : Layout V r l} {u : Slot r l} {a : Slot r l → Fin (y+1)}

def meets (f : Layout V r l) (u : Slot r l) (p : V × V) : Prop :=
  p.1 = f u ∧ p.2 ∉ imageSet f ∨ p.2 = f u ∧ p.1 ∉ imageSet f

def contacts (d : ℕ) (f : Layout V r l) (G : Graph V) (u : Slot r l) :=
  (options d univ G).filter (meets f u)

def contactRate (d : ℕ) (f : Layout V r l) (G : Graph V) (u : Slot r l) : ℝ :=
  (#(contacts d f G u):ℝ) / #(options d univ G)

omit [Fintype V] in
lemma unique_meet {u' : Slot r l} {p : V × V} (h : meets f u p) (h' : meets f u' p) :
    u = u' := by
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases h' with ⟨h₃,_⟩|⟨h₃,_⟩
  · exact f.injective (h₁.symm.trans h₃)
  · exact (h₂ (h₃ ▸ mem_imageSet _ _)).elim
  · exact (h₂ (h₃ ▸ mem_imageSet _ _)).elim
  exact f.injective (h₁.symm.trans h₃)

lemma contact_count (hs : Simple G) (hu : f u ∈ active d univ G) :
    2*#(active d univ G) ≤ #(contacts d f G u) + 2*(d+r*l) := by
  let S := partners d univ G (f u) \ imageSet f
  have hS (v : V) (hv : v ∈ S) : (f u,v) ∈ options d univ G := by
    obtain ⟨ha,hn,hm⟩ := mem_filter.mp (mem_sdiff.mp hv).1
    exact mem_options.mpr ⟨mem_active.mp hu,mem_active.mp ha,hn,hm⟩
  have h : ({f u} ×ˢ S) ∪ (S ×ˢ {f u}) ⊆ contacts d f G u := by
    rintro ⟨x,y⟩ he
    simp only [mem_union,mem_product,mem_singleton] at he
    rcases he with ⟨rfl,h⟩|⟨h,rfl⟩
    · exact mem_filter.mpr ⟨hS _ h,Or.inl ⟨rfl,(mem_sdiff.mp h).2⟩⟩
    exact mem_filter.mpr ⟨flip_option hs (hS _ h),Or.inr ⟨rfl,(mem_sdiff.mp h).2⟩⟩
  have hd : Disjoint ({f u} ×ˢ S) (S ×ˢ {f u}) := by
    apply disjoint_left.mpr
    rintro _ ha hb
    have hx := mem_singleton.mp (mem_product.mp ha).1
    exact (mem_sdiff.mp (mem_product.mp hb).1).2 (hx ▸ mem_imageSet _ _)
  have hh := card_le_card h
  rw [card_union_of_disjoint hd,card_product,card_product,
    card_singleton,one_mul,mul_one] at hh
  have hp : #(partners d univ G (f u)) ≤ #S + r*l := by
    rw [← card_imageSet f]
    exact (card_le_card (show partners d univ G (f u) ⊆ S ∪ imageSet f from
      fun v hv => mem_union.mpr (or_iff_not_imp_right.mpr fun h =>
        mem_sdiff.mpr ⟨hv,h⟩))).trans (card_union_le _ _)
  have hc := card_partners hu
  omega

lemma contact_bounds (s : Stage d i G) :
    0 ≤ contactRate d f G u ∧ contactRate d f G u ≤ 1 :=
  ⟨by unfold contactRate; positivity,
   (div_le_one s.card_pos).mpr (by exact_mod_cast card_le_card (filter_subset _ _))⟩

lemma contact_estimate (s : Stage d i G) (hu : f u ∈ active d univ G) :
    ratio d G - 2*((d:ℝ)+r*l) / #(options d univ G) ≤ contactRate d f G u := by
  rw [contactRate,ratio_eq,← sub_div]
  apply div_le_div_of_nonneg_right _ s.card_pos.le
  rw [sub_le_iff_le_add]
  exact_mod_cast contact_count s.valid.simple hu

lemma margin_link (f : Layout V r l) (d : ℕ) (G : Graph V) (v w : V) (u : Slot r l) :
    margin d f (link G v w) u ≤ margin d f G u := by
  have hh := card_le_card (external_mono f (J:=link G v w) (fun _ _ => Or.inl) u)
  exact Nat.sub_le_sub_left hh _

lemma margin_strict (hs : Simple G) (hp : (v,w) ∈ options d univ G)
    (h : meets f u (v,w)) :
    margin d f (link G v w) u ≤ margin d f G u - 1 := by
  have ht : #(externalN f G u) < #(externalN f (link G v w) u) := by
    apply card_lt_card
    refine ⟨external_mono _ (fun _ _ => Or.inl) _,?_⟩
    intro hh
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · change v = f u at h₁
      subst v
      exact (mem_options.mp hp).2.2.2 (mem_neighbors.mp (mem_sdiff.mp (hh
        (mem_sdiff.mpr ⟨mem_neighbors.mpr (Or.inr (Or.inl ⟨rfl,rfl⟩)),h₂⟩))).1)
    change w = f u at h₁
    subst w
    exact (mem_options.mp (flip_option hs hp)).2.2.2 (mem_neighbors.mp (mem_sdiff.mp (hh
      (mem_sdiff.mpr ⟨mem_neighbors.mpr (Or.inr (Or.inr ⟨rfl,rfl⟩)),h₂⟩))).1)
  unfold margin
  omega

end LastCycles
