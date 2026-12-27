module

public import BalancedExchange.Splits

@[expose] public section
open Finset

-- BEGIN COLOR DEFINITIONS
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V]

/-- The integer occupancy of a label in a set. -/
def countAt (p : V → B) (S : Finset V) (i : B) : ℤ :=
  ↑(#(S ∩ block p i))

/-- The number of vertices that change label. -/
def edits (p q : V → B) : ℕ := #(univ.filter fun x => p x ≠ q x)

/-- Ordinary vertices in the exceptional block have label `none`.
    All other blocks use labels of the form `some i`. -/
def Equitable (p : V → Option B) (S : Finset V) : Prop :=
  ∀ i j : B, countAt p S (some i) ≤ countAt p S (some j) + 1

/-- Every ordinary block is full, and the special block has one reserved
    place for the exceptional vertex. -/
def Reserved (p : V → Option B) (n : ℕ) : Prop :=
  #(block p none) + 1 = n ∧ ∀ i : B, #(block p (some i)) = n

/-- The special block incurs a linear cost on its ordinary members. -/
def objective [Fintype B] (L : Finset (Finset V)) (c : Finset V → ℝ)
    (fee : V → ℝ) (p : V → Option B) : ℝ :=
  (∑ v ∈ block p none, fee v) + energy L c p

/-- Trade a member of the special block for a vertex outside it. -/
def Trade (p q : V → Option B) (u v : V) : Prop :=
  block q none = insert v ((block p none).erase u)

end BalancedExchange
-- END COLOR DEFINITIONS

namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V]
  {p q r : V → B} {A S T : Finset V} {u v : V}

def tick (x i : B) : ℤ := if x = i then 1 else 0

theorem count_sum (p : V → B) (S : Finset V) (i : B) :
    countAt p S i = ∑ x ∈ S, tick (p x) i := by
  unfold countAt tick
  rw [← sum_filter, show S.filter (fun x => p x = i) = S ∩ block p i by ext; simp [in_block]]
  simp

theorem count_sub (p : V → B) (i : B) (sub : S ⊆ T) :
    countAt p T i = countAt p S i + countAt p (T \ S) i := by
  simp only [count_sum]
  rw [← sum_union (show Disjoint S (T \ S) by rw [disjoint_left]; grind),
    show S ∪ (T \ S) = T by ext; grind]

theorem count_union (p : V → B) (i : B) (dis : Disjoint S T) :
    countAt p (S ∪ T) i = countAt p S i + countAt p T i := by
  simp only [count_sum, sum_union dis]

theorem count_mono (p : V → B) (i : B) (sub : S ⊆ T) :
    countAt p S i ≤ countAt p T i := by
  unfold countAt
  exact Int.ofNat_le.mpr (card_le_card (by grind))

theorem count_agree (eq : ∀ x ∈ S, p x = q x) (i : B) :
    countAt p S i = countAt q S i := by
  rw [count_sum, count_sum]
  exact sum_congr rfl fun x hx => by rw [eq x hx]

def LocalTo (p q : V → B) (S : Finset V) : Prop :=
  ∀ x ∉ S, q x = p x

omit [DecidableEq V] [DecidableEq B] [Fintype V] in
theorem LocalTo.mono (h : LocalTo p q S) (sub : S ⊆ T) : LocalTo p q T :=
  fun x out => h x (fun hx => out (sub hx))

theorem LocalTo.enlarge (h : LocalTo p q S) (sub : S ⊆ T) (i : B) :
    countAt q T i - countAt p T i = countAt q S i - countAt p S i := by
  rw [count_sub q i sub, count_sub p i sub,
    count_agree (p := q) (q := p) (S := T \ S) (fun x hx => h x (mem_sdiff.mp hx).2)]
  omega

def glue (S : Finset V) (q r : V → B) (x : V) : B := if x ∈ S then q x else r x

theorem glue_counts (left : LocalTo p q S) (right : ∀ x ∈ S, r x = p x)
    (A : Finset V) (i : B) :
    countAt (glue S q r) A i - countAt p A i =
    countAt q A i - countAt p A i + (countAt r A i - countAt p A i) := by
  simp only [count_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  by_cases mem : x ∈ S
  · simp [glue, mem, right x mem]
  · simp [glue, mem, left x mem]

theorem glue_edits (p q r : V → B) (S : Finset V) :
    edits p (glue S q r) ≤ edits p q + edits p r := by
  unfold edits
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  simp only [mem_filter, mem_union, glue] at *
  grind

end BalancedExchange
