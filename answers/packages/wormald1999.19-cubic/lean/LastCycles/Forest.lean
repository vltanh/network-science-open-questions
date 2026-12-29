module

public import LastCycles.StrandCut

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A : Type} {E F : Finset (A × A)} {a b i : ℕ} {e : A × A} {v : A}

/-- Disjoint paths with Catalan product a and b components containing edges. -/
inductive Forest : Finset (A × A) → ℕ → ℕ → Prop
  | empty : Forest ∅ 1 0
  | attach {E : Finset (A × A)} {a b : ℕ} (h : Forest E a b) (p : Strand A) (hp : 0 < p.len)
      (hd : Disjoint (ends E) p.labels) :
      Forest (E ∪ p.edges) (a*catalan p.len) (b+1)

namespace Forest

variable {p : Strand A}

lemma extend (h : Forest E a b) (hd : Disjoint (ends E) p.labels) :
    ∃ b', Forest (E ∪ p.edges) (a*catalan p.len) b' := by
  rcases Nat.eq_zero_or_pos p.len with h₀|h₁
  · have he := card_eq_zero.mp (p.edge_count.trans h₀)
    exact ⟨b,by simpa [h₀,he] using h⟩
  exact ⟨_,h.attach p h₁ hd⟩

lemma pieces (h : Forest E a b) (hd : Disjoint (ends E) p.labels)
    (hi : i < p.len) :
    ∃ b', Forest (E ∪ p.edges.erase (p.step i))
      (a * (catalan i * catalan (p.len-1-i))) b' := by
  obtain ⟨b',h'⟩ := h.extend (p:=p.left hi) (hd.mono_right (p.left_labels hi))
  have hd' : Disjoint (ends (E ∪ (p.left hi).edges)) (p.right hi).labels := by
    rw [ends_union,disjoint_union_left]
    exact ⟨hd.mono_right (p.right_labels hi),
      (p.cut_apart hi).mono_left (p.left hi).all_labels⟩
  rw [p.cut_edges hi,← union_assoc,← mul_assoc]
  exact h'.extend hd'

lemma sizes (h : Forest E a b) : #(ends E) = #E+b := by
  induction h with
  | empty => simp [ends]
  | @attach E a b h p hp hd ih =>
    have hh : Disjoint E p.edges := ends_split (hd.mono_right p.all_labels)
    rw [ends_union,Strand.used hp,card_union_of_disjoint hd,card_union_of_disjoint hh,
      p.edge_count,p.label_count,ih]
    omega

lemma loads (h : Forest E a b) (v : A) : loadAt E v ≤ 2 := by
  induction h with
  | empty => simp [loadAt]
  | @attach E a b h p hp hd ih =>
    have hh := hd.mono_right p.all_labels
    rw [load_union hh]
    by_cases hv : v ∈ ends E
    · rw [load_zero (disjoint_left.mp hh hv),add_zero]
      exact ih
    rw [load_zero hv,zero_add]
    exact p.load_bound v

lemma components_pos (h : Forest E a b) (he : E.Nonempty) : 0 < b := by
  cases h with
  | empty => exact (not_nonempty_empty he).elim
  | attach => exact Nat.succ_pos _

lemma unit (h : Forest E a b) (he : E = ∅) : a = 1 := by
  cases h with
  | empty => rfl
  | @attach E a b h p hp hd =>
    have hh := (union_eq_empty.mp he).2
    rw [← p.edge_count,hh,card_empty] at hp
    omega

end Forest

end LastCycles
