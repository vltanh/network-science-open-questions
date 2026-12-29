module

public import DisjointDensity.Cliques

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

namespace Subcubic

variable {V : Type} {H : Arc V}

theorem reverse (hh : Simple H) (S T : Finset V) : edges H S T = edges H T S := by
  unfold edges
  apply card_bij fun p _ => p.swap
  · rintro ⟨p,q⟩ hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hm).symm, hh.2 _ _ he⟩
  · exact fun _ _ _ _ he => Prod.swap_injective he
  · rintro ⟨p,q⟩ hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    exact ⟨(q,p),mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hm).symm,hh.2 _ _ he⟩,rfl⟩

theorem bySource (S T : Finset V) :
    edges H S T = ∑ v ∈ S, #(T.filter (H v)) := by
  rw [edges,← Nat.cast_id (#_),← sum_boole,sum_product]
  simp_rw [sum_boole, Nat.cast_id]

def missingGraph (H : Arc V) : Arc V := fun x y => x ≠ y ∧ ¬ H x y

theorem complement (H : Arc V) {S T : Finset V} (hd : Disjoint S T) :
    missing (fun x y => x ≠ y ∧ ¬ H x y) S T = edges H S T := by
  change missing (missingGraph H) S T = _
  unfold missing edges
  congr 1
  apply filter_congr
  rintro ⟨u,v⟩ he
  obtain ⟨hu,hv⟩ := mem_product.mp he
  have hn : u ≠ v := fun e => disjoint_left.mp hd (e ▸ hu) hv
  simp [missingGraph,hn]

variable [Fintype V]

theorem extra (hd : ∀ v, #(univ.filter (H v)) ≤ 3) (S A B : Finset V) (h : S ⊆ A) :
    edges H A B + 3*#S ≤ edges H S B + 3*#A := by
  have hl : ∑ v ∈ A \ S, #(B.filter (H v)) ≤ ∑ _v ∈ A \ S, 3 :=
    sum_le_sum fun v _ => (card_le_card (filter_subset_filter _ (subset_univ B))).trans (hd v)
  rw [sum_const,smul_eq_mul] at hl
  rw [bySource,bySource, ← sum_sdiff h,← card_sdiff_add_card_eq_card h]
  omega

theorem move (hh : Simple H) (hd : ∀ v, #(univ.filter (H v)) ≤ 3)
    {X : Finset V} {v w : V} (hv : v ∈ X) (hw : w ∈ Xᶜ) (he : H v w) :
    edges H (X.erase v) (X.erase v)ᶜ ≤ edges H X Xᶜ + 1 := by
  have h₁ : 1 ≤ #(Xᶜ.filter (H v)) := card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,he⟩⟩
  have h₂ : #((X.erase v).filter (H v)) ≤ 2 := by
    have hb := hd v
    have hd' : Disjoint (X.filter (H v)) (Xᶜ.filter (H v)) :=
      disjoint_of_subset_left (filter_subset _ _) (disjoint_of_subset_right
        (filter_subset _ _) disjoint_compl_right)
    have hu := card_union_of_disjoint hd'
    rw [← filter_union, union_compl] at hu
    exact (card_le_card (filter_subset_filter _ (erase_subset v X))).trans (by omega)
  have h₃ : edges H X Xᶜ = edges H (X.erase v) Xᶜ + #(Xᶜ.filter (H v)) := by
    rw [bySource,bySource,sum_erase_add _ _ hv]
  rw [h₃,compl_erase,reverse hh,bySource,sum_insert (by simpa),← bySource,reverse hh]
  omega

theorem shrink (hh : Simple H)
    (hc : ∀ X : Finset V, X.Nonempty → Xᶜ.Nonempty → ∃ v ∈ X, ∃ w ∈ Xᶜ, H v w)
    (hd : ∀ v, #(univ.filter (H v)) ≤ 3)
    (M : ℕ) (X : Finset V) (hX : M ≤ #X) (hn : #X < Fintype.card V) :
    ∃ Y : Finset V, #Y = M ∧ edges H Y Yᶜ + M ≤ edges H X Xᶜ + #X := by
  by_cases h : #X = M
  · exact ⟨X,h,by omega⟩
  obtain ⟨v,hv,w,hw,he⟩ := hc X (card_pos.mp (by omega))
    (card_pos.mp (by rw [card_compl]; omega))
  have hl := card_erase_add_one hv
  obtain ⟨Y,hy,hm⟩ := shrink hh hc hd M (X.erase v) (by omega) (by omega)
  have hp := move hh hd hv hw he
  exact ⟨Y,hy,by omega⟩
termination_by #X
decreasing_by omega


theorem fill (hh : Simple H)
    (hc : ∀ X : Finset V, X.Nonempty → Xᶜ.Nonempty → ∃ v ∈ X, ∃ w ∈ Xᶜ, H v w)
    (hd : ∀ v, #(univ.filter (H v)) ≤ 3)
    {M : ℕ} (hn : Fintype.card V = 2*M) (S T : Finset V)
    (ht : T.Nonempty) (hst : Disjoint S T) (hle : #T ≤ #S) :
    ∃ Y : Finset V, #Y = M ∧
      edges H Y Yᶜ + M + 3*(#S+#T) ≤ edges H S T + 3*(2*M) + max M (max #S #T) := by
  have hst' : S ⊆ Tᶜ := subset_compl_iff_disjoint_right.mpr hst
  have hle' := card_le_card hst'
  rw [card_compl,hn] at hle'
  have hp := card_pos.mpr ht
  have hub := card_le_univ T
  obtain ⟨X,hs,hx,he⟩ := exists_subsuperset_card_eq hst' (le_max_right M #S)
    (by rw [card_compl,hn];omega)
  have ha := extra hd S X Xᶜ hs
  have hb := extra hd T Xᶜ S (by simpa using compl_le_compl hx)
  rw [reverse hh Xᶜ, reverse hh T] at hb
  obtain ⟨Y,hy,hc'⟩ := shrink hh hc hd M X (by omega) (by omega)
  refine ⟨Y,hy,?_⟩
  rw [card_compl,hn] at hb
  omega

theorem partition (hh : Simple H)
    (hc : ∀ X : Finset V, X.Nonempty → Xᶜ.Nonempty → ∃ v ∈ X, ∃ w ∈ Xᶜ, H v w)
    (hd : ∀ v, #(univ.filter (H v)) ≤ 3)
    {M : ℕ} (hn : Fintype.card V = 2*M) (S T : Finset V)
    (hs : S.Nonempty) (ht : T.Nonempty) (hst : Disjoint S T) :
    ∃ Y : Finset V, #Y = M ∧
      edges H Y Yᶜ + M + 3*(#S+#T) ≤ edges H S T + 3*(2*M) + max M (max #S #T) := by
  rcases le_total #T #S with h|h
  · exact fill hh hc hd hn S T ht hst h
  · rw [Nat.add_comm #S #T,reverse hh S,max_comm #S #T]
    exact fill hh hc hd hn T S hs hst.symm h

end Subcubic

open Subcubic

/-- For a connected graph of maximum degree three, the complement itself suffices.
See `thm:subcubic`. -/
theorem subcubic (V : Type) [Fintype V] (H : Arc V) (hh : Simple H)
    (hc : ∀ X : Finset V, X.Nonempty → Xᶜ.Nonempty → ∃ v ∈ X, ∃ w ∈ Xᶜ, H v w)
    (hd : ∀ v, #(univ.filter (H v)) ≤ 3)
    (M B : ℕ) (hn : Fintype.card V = 2*M) (hm : 12 ≤ M) (hb : B ≤ M^2) :
    let G : Arc V := fun x y => x ≠ y ∧ ¬ H x y
    AtLeast G (M^2 - B) M ↔ Bisects H B := by
  let G : Arc V := missingGraph H
  change AtLeast G _ M ↔ _
  have hp : 0 < M := by omega
  have hl : (0:ℝ) < M := by exact_mod_cast hp
  rw [squared _ _ _ _ hp]
  constructor
  · rintro ⟨S,T,hs,ht,hst,he⟩
    obtain ⟨Y,hy,hc'⟩ := partition hh hc hd hn S T hs ht hst
    have htot : #S + #T ≤ 2*M := by
      rw [← card_union_of_disjoint hst,← hn]
      exact card_le_univ _
    refine ⟨Y,by rw [hy,hn],?_⟩
    have h : (edges H Y Yᶜ : ℝ) ≤ (M:ℝ)*(M-density G S T) + 1/2 := by
      unfold density scale
      apply Clique.numeric _ _ _ _ (edges H S T) _
      · exact_mod_cast hm
      · exact_mod_cast card_pos.mpr hs
      · exact_mod_cast card_pos.mpr ht
      · positivity
      · exact_mod_cast htot
      · have hx := Clique.total G S T
        rw [show missing G S T = _ from complement H hst] at hx
        exact_mod_cast hx
      · exact_mod_cast hc'
    rw [div_le_iff₀ hl,Nat.cast_sub hb,Nat.cast_pow] at he
    have h' : (edges H Y Yᶜ : ℝ) < B + 1 := by linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast h')
  · rintro ⟨Y,hy,he⟩
    have h₁ : #Y = M := by omega
    have h₂ : #Yᶜ = M := by rw [card_compl,hn]; omega
    refine ⟨Y,Yᶜ,card_pos.mp (by omega),card_pos.mp (by omega),disjoint_compl_right,?_⟩
    have hx := Clique.total G Y Yᶜ
    rw [show missing G Y Yᶜ = edges H Y Yᶜ from complement H disjoint_compl_right,h₁,h₂,← sq] at hx
    rw [density,scale,h₁,h₂,← sq,Real.sqrt_sq hl.le]
    apply div_le_div_of_nonneg_right _ hl.le
    exact_mod_cast (show M^2 - B ≤ edges G Y Yᶜ by omega)

end DisjointDensity
