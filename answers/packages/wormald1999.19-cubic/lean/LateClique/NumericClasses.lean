module

public import LateClique.TailLaw

@[expose] public section
open Finset Filter Topology
noncomputable section

namespace LateClique.Cubic

abbrev E := fullSet 4

lemma target : Target 3 E := full_target 3

lemma card_E : #E = 6 := by
  have := target.size (by decide)
  omega

/-- Classes for the transpose of the one-edge deletion operator.
Only the number of edges and the size of the support matter for insertions. -/
structure Row (α : Type) where
  zero : α
  single : α
  wedge : α
  matching : α
  triangle : α
  spanning : α
  four : α
  five : α
  full : α

def Row.get {α : Type} (f : Row α) (e a : ℕ) : α :=
  match e with
  | 0 => f.zero
  | 1 => f.single
  | 2 => if a = 3 then f.wedge else f.matching
  | 3 => if a = 3 then f.triangle else f.spanning
  | 4 => f.four
  | 5 => f.five
  | _ => f.full

def Row.map {α β : Type} (f : Row α) (g : α → β) : Row β :=
  ⟨g f.zero, g f.single, g f.wedge, g f.matching, g f.triangle,
    g f.spanning, g f.four, g f.five, g f.full⟩

lemma Row.get_map {α β : Type} (f : Row α) (g : α → β) (e a : ℕ) :
    (f.map g).get e a = g (f.get e a) := by
  unfold get
  split <;> first | rfl | split <;> rfl

def Row.weight {α : Type} (f : Row α) (U : EdgeSet 4) : α :=
  f.get #U #(support U)

/-- Sum the weight of the new class over all ways to insert one edge. -/
def Row.parents (f : Row ℝ) : Row ℝ :=
  ⟨6 * f.single, 4 * f.wedge + f.matching, 3 * f.spanning + f.triangle,
    4 * f.spanning, 3 * f.four, 3 * f.four, 2 * f.five, f.full, 0⟩

variable {U : EdgeSet 4} {p : Fin 4 × Fin 4}

def within (S : Finset (Fin 4)) :=
  E.filter fun q => q.1 ∈ S ∧ q.2 ∈ S

lemma within_card (S : Finset (Fin 4)) :
    #(within S) = (#S * #S - #S) / 2 := by
  have h : within S = S.offDiag.filter (fun q => q.1 < q.2) := by
    ext q
    simp [within,E,fullSet,mem_offDiag]
    grind
  have h' : #(S.offDiag.filter (fun q => q.1 < q.2)) =
      #(S.offDiag.filter (fun q => ¬ q.1 < q.2)) := by
    apply card_bij' (fun q _ => q.swap) (fun q _ => q.swap) <;>
      simp [mem_offDiag] <;> grind
  have he := card_filter_add_card_filter_not (s := S.offDiag) (fun q => q.1 < q.2)
  rw [offDiag_card] at he
  rw [h]
  omega

lemma within_support (hu : U ⊆ E) : U ⊆ within (support U) :=
  fun _ hp => mem_filter.mpr ⟨hu hp, ends_in_support hp⟩

lemma classes (hu : U ⊆ E) (F : ℕ → ℕ → Prop)
    (h0 : F 0 0) (h1 : F 1 2) (h2 : F 2 3) (h3 : F 2 4) (h4 : F 3 3)
    (h5 : F 3 4) (h6 : F 4 4) (h7 : F 5 4) (h8 : F 6 4) : F #U #(support U) := by
  have ha := card_le_univ (support U)
  rw [Fintype.card_fin] at ha
  have he := card_le_card (within_support hu)
  rw [within_card] at he
  have hlow : #(support U) ≤ 2 * #U := by
    rw [← incidence_sum target hu]
    simpa using sum_le_sum (s := support U) (fun v hv => show 1 ≤ #(star U v) from
      card_pos.mpr (mem_filter.mp hv).2)
  generalize #(support U) = a at *
  generalize #U = e at *
  have h : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;> norm_num at he <;> grind

inductive Shape : ℕ → ℕ → Prop
  | zero : Shape 0 0
  | single : Shape 1 2
  | wedge : Shape 2 3
  | matching : Shape 2 4
  | triangle : Shape 3 3
  | spanning : Shape 3 4
  | four : Shape 4 4
  | five : Shape 5 4
  | full : Shape 6 4

lemma shape (hu : U ⊆ E) : Shape #U #(support U) := by
  exact classes hu Shape .zero .single .wedge .matching .triangle .spanning .four .five .full

lemma support_insert (U : EdgeSet 4) (p : Fin 4 × Fin 4) :
    support (insert p U) = insert p.1 (insert p.2 (support U)) := by
  ext v
  simp [mem_support,or_assoc]

lemma new_support (hp : p ∈ E \ U) :
    #(support (insert p U)) =
      if p ∈ within (support U) then #(support U)
      else if p ∈ within (support U)ᶜ then #(support U)+2 else #(support U)+1 := by
  have he := (mem_sdiff.mp hp).1
  have hne := (target.1 p he).ne
  rw [support_insert]
  by_cases hx : p.1 ∈ support U <;> by_cases hy : p.2 ∈ support U <;>
    simp [within, he, hx, hy, hne, card_insert_of_notMem]

lemma outside_subset (U : EdgeSet 4) : within (support U)ᶜ ⊆ E \ U := by
  intro p hp
  obtain ⟨he,hs,_⟩ := mem_filter.mp hp
  exact mem_sdiff.mpr ⟨he,fun h => (mem_compl.mp hs) (ends_in_support h).1⟩

lemma parent_sum (hu : U ⊆ E) (f : Row ℝ) :
    ∑ p ∈ E \ U, f.weight (insert p U) = f.parents.weight U := by
  let S := support U
  let h (n : ℕ) := f.get (#U+1) n
  have hsum (p : Fin 4 × Fin 4) (hp : p ∈ E \ U) :
      f.weight (insert p U) = h (#S+1) +
        (if p ∈ within S \ U then h #S - h (#S+1) else 0) +
        (if p ∈ within Sᶜ then h (#S+2) - h (#S+1) else 0) := by
    have he := (mem_sdiff.mp hp).2
    rw [Row.weight,card_insert_of_notMem he,new_support hp]
    have hnot : p ∈ within S → p ∉ within Sᶜ := by
      intro h₁ h₂
      exact (mem_compl.mp (mem_filter.mp h₂).2.1) (mem_filter.mp h₁).2.1
    change h (if p ∈ within S then #S else if p ∈ within Sᶜ then #S+2 else #S+1) = _
    by_cases hi : p ∈ within S
    · simp [hi,he,hnot hi]
    by_cases ho : p ∈ within Sᶜ <;> simp [hi,ho]
  have hi : within S \ U ⊆ E \ U := sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
  rw [sum_congr rfl hsum, sum_add_distrib, sum_add_distrib,
    sum_ite_mem _ _ (fun _ => h #S - h (#S+1)),
    sum_ite_mem _ _ (fun _ => h (#S+2) - h (#S+1)),
    inter_eq_right.mpr hi, inter_eq_right.mpr (outside_subset U),
    sum_const, sum_const, sum_const, card_sdiff_of_subset hu, card_E,
    card_sdiff_of_subset (within_support hu), within_card, within_card,
    card_compl, Fintype.card_fin]
  simp only [nsmul_eq_mul,h,S,Row.weight]
  have hs := shape hu
  generalize #U = e at hs ⊢
  generalize #(support U) = a at hs ⊢
  cases hs <;> norm_num [Row.get, Row.parents] <;> ring

end LateClique.Cubic
