module

public import HakimiCircuits.Reverse
public import HakimiCircuits.Bypass
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

open Finset
open scoped Classical

namespace HakimiCircuits


/-- Digons in one parallel class. -/
def digon (x : ℕ) := x.choose 2

def ordered (A : Adj) (V : Finset ℕ) (i j : ℕ) :=
  if i<j then paths A V i j else 0

/-- Contribution at a new label with multiplicities x to the old labels. -/
def around (A : Adj) (V : Finset ℕ) (x : ℕ → ℕ) :=
  (∑ i ∈ V, digon (x i)) +
  ∑ i ∈ V, ∑ j ∈ V, ordered A V i j * x i * x j

/-- Select each circuit at its largest label. Order the two distinct neighbors
    of a longer circuit increasingly. -/
def countAux (A : Adj) : ℕ → Finset ℕ → ℕ
  | 0, _ => 0
  | k+1, V =>
    if h : V.Nonempty then
      let x := V.max' h
      countAux A k (V.erase x) + around A (V.erase x) (A x)
    else 0

def circuits (A : Adj) (V : Finset ℕ) := countAux A V.card V

variable {A B : Adj} {V U : Finset ℕ} {s t v i j x y k m : ℕ}

theorem digon_succ (i : ℕ) : digon (i+1) = digon i + i := by
  unfold digon
  rw [Nat.choose_succ_succ,Nat.choose_one_right,add_comm]

theorem digon_balance (x f : ℕ) :
    digon x + f*(x+f) = digon (x+f) + digon (f+1) := by
  induction x with
  | zero =>
    have h : 2*digon f + f = f*f := by
      induction f with
      | zero => rfl
      | succ i ih => rw [digon_succ]; nlinarith
    rw [digon_succ,zero_add,show digon 0=0 by rfl]
    omega
  | succ x ih =>
    rw [digon_succ,show x+1+f=x+f+1 by omega,digon_succ (x+f)]
    nlinarith

theorem around_congr {w z : ℕ → ℕ}
    (hg : ∀ i ∈ V, ∀ j ∈ V, A i j = B i j)
    (hw : ∀ i ∈ V, w i = z i) :
    around A V w = around B V z := by
  unfold around
  congr 1
  · exact sum_congr rfl fun i hi => by rw [hw i hi]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  unfold ordered
  rw [hw i hi,hw j hj,paths_congr hi hg]

theorem countAux_congr (k : ℕ) (hg : ∀ i ∈ V, ∀ j ∈ V, A i j = B i j) :
    countAux A k V = countAux B k V := by
  induction k generalizing V with
  | zero => rfl
  | succ k ih =>
    rw [countAux,countAux]
    by_cases h : V.Nonempty
    · rw [dite_eq_left h,dite_eq_left h]
      have hh (x : ℕ) : ∀ i ∈ V.erase x, ∀ j ∈ V.erase x, A i j = B i j :=
        fun i hi j hj => hg i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
      have he := hh (V.max' h)
      dsimp only
      rw [ih he,around_congr he (fun i hi => hg _ (V.max'_mem h) i (mem_of_mem_erase hi))]
    · simp [h]

theorem circuits_congr (hg : ∀ i ∈ V, ∀ j ∈ V, A i j = B i j) :
    circuits A V = circuits B V := countAux_congr _ hg

theorem circuits_insert (A : Adj) (hv : ∀ i ∈ V, i < v) :
    circuits A (insert v V) = circuits A V + around A V (A v) := by
  have h : v ∉ V := fun h => lt_irrefl _ (hv _ h)
  have he : (insert v V).max' (insert_nonempty _ _) = v := by
    apply le_antisymm
    · apply max'_le
      intro i hi
      rcases mem_insert.mp hi with rfl | h
      · exact le_rfl
      · exact (hv i h).le
    · exact le_max' _ _ (mem_insert_self _ _)
  unfold circuits
  rw [card_insert_of_notMem h,countAux,dite_eq_left (insert_nonempty v V)]
  simp only [he,erase_insert h]

end HakimiCircuits
