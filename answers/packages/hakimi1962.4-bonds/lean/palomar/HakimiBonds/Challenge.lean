module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open Finset
open scoped Classical

namespace HakimiBonds

abbrev Adj := ℕ → ℕ → ℕ

structure Undirected (A : Adj) : Prop where
  symm : ∀ x y, A x y = A y x
  diag : ∀ x, A x x = 0

def row (A : Adj) (V : Finset ℕ) (x : ℕ) : ℕ := ∑ y ∈ V, A x y

def total (A : Adj) (V : Finset ℕ) : ℕ := ∑ x ∈ V, row A V x

abbrev Pair := ℕ × ℕ

def support (A : Adj) (V : Finset ℕ) : Finset Pair :=
  (V ×ˢ V).filter fun p => p.1 < p.2 ∧ 0 < A p.1 p.2

def cross (S : Finset ℕ) (p : Pair) : Prop := (p.1 ∈ S ↔ p.2 ∉ S)

noncomputable def cut (A : Adj) (V S : Finset ℕ) : Finset Pair :=
  (support A V).filter (cross S)

noncomputable def cuts (A : Adj) (V : Finset ℕ) : Finset (Finset Pair) :=
  V.powerset.image (cut A V)

def Separates (A : Adj) (V : Finset ℕ) (C : Finset Pair) : Prop :=
  ∃ S ⊆ V, (cut A V S).Nonempty ∧ cut A V S ⊆ C

noncomputable def bonds (A : Adj) (V : Finset ℕ) : Finset (Finset Pair) :=
  (cuts A V).filter fun C => C.Nonempty ∧ ∀ D ∈ cuts A V, D.Nonempty → D ⊆ C → D = C

noncomputable def beta (A : Adj) (V : Finset ℕ) : ℕ := (bonds A V).card

def Realizes (A : Adj) (V : Finset ℕ) (d : ℕ → ℕ) : Prop :=
  Undirected A ∧ ∀ x ∈ V, row A V x = d x

def Simple (H : Adj) : Prop := Undirected H ∧ ∀ x y, H x y ≤ 1

def Reserve (H : Adj) (V : Finset ℕ) (d : ℕ → ℕ) : Prop :=
  Simple H ∧ ∃ u : ℕ, ∑ x ∈ V, d x = total H V + 2*u ∧
    ∀ x ∈ V, row H V x ≤ d x ∧ d x ≤ row H V x + u

def absent (A : Adj) (V : Finset ℕ) (x : ℕ) : Finset ℕ :=
  (V.erase x).filter (fun y => A x y = 0)

def marked (A : Adj) (V : Finset ℕ) (j x : ℕ) : Finset (Finset ℕ) :=
  ((absent A V x).powersetCard j).image (insert x)

def excluded (A : Adj) (V : Finset ℕ) (j : ℕ) : Finset (Finset ℕ) :=
  V.biUnion (marked A V j)

def first (V : Finset ℕ) (d : ℕ → ℕ) (m D : ℕ) : ℕ :=
  max (((∑ x ∈ V, (V.card - 1 - d x)) + 1) / 2)
    (V.card.choose 2 + (D - (V.card - 1)) - m)

def second (V : Finset ℕ) (d : ℕ → ℕ) (m D : ℕ) : ℕ :=
  max (V.filter (fun x => d x + 3 ≤ V.card)).card (2*first V d m D - V.card)

def holes (H : Adj) (V : Finset ℕ) : ℕ := V.card.choose 2 - (support H V).card

def MaximalReserve (H : Adj) (V : Finset ℕ) (d : ℕ → ℕ) : Prop :=
  Reserve H V d ∧ ∀ G, Reserve G V d → support H V ⊆ support G V →
    support G V = support H V

end HakimiBonds

open HakimiBonds

namespace HakimiBondsChallenge

variable {V : Finset ℕ} {A B H : Adj} {d : ℕ → ℕ} {C : Finset Pair} {m t D : ℕ}

theorem bond_iff_minimal :
    C ∈ bonds A V ↔ Separates A V C ∧ ∀ D ⊆ C, Separates A V D → D = C := by sorry

theorem beta_mono (h : support H V ⊆ support A V) : beta H V ≤ beta A V := by sorry

theorem support_bound (A : Adj) (V : Finset ℕ) : (support A V).card ≤ beta A V := by sorry

theorem beta_upper (A : Adj) (hv : V.Nonempty) : 2 * beta A V + 2 ≤ 2 ^ V.card := by sorry

theorem sparse {V : Finset ℕ} {d : ℕ → ℕ} {m : ℕ}
    (hs : ∑ z ∈ V, d z = 2*m) (hd : ∀ z ∈ V, d z ≤ m) :
    ∃ A, Realizes A V d ∧ beta A V ≤ V.card := by sorry

theorem minimum_test (V : Finset ℕ) (d : ℕ → ℕ) (t : ℕ) :
    (∃ A, Realizes A V d ∧ beta A V ≤ t) ↔
      ∃ A, Realizes A V d ∧ (support A V).card ≤ t := by sorry

theorem minimizer_iff (h : Realizes A V d) :
    (∀ B, Realizes B V d → beta A V ≤ beta B V) ↔
      beta A V = (support A V).card ∧
      ∀ B, Realizes B V d → (support A V).card ≤ (support B V).card := by sorry

theorem reserve_iff (hh : Simple H) :
    Reserve H V d ↔ ∃ A, Realizes A V d ∧ support H V ⊆ support A V := by sorry

theorem maximum_test (V : Finset ℕ) (d : ℕ → ℕ) (t : ℕ) :
    (∃ A, Realizes A V d ∧ t ≤ beta A V) ↔
    ∃ H, Reserve H V d ∧ t ≤ beta H V := by sorry

theorem intervals (hh : Simple H) (hs : ∑ x ∈ V, d x = 2*m) :
    Reserve H V d ↔ ∃ u, m + holes H V = V.card.choose 2 + u ∧
    ∀ x ∈ V, V.card-1 ≤ d x + (absent H V x).card ∧
      d x + (absent H V x).card ≤ V.card-1 + u := by sorry

theorem maximizer_iff (h : Realizes A V d) :
    (∀ B, Realizes B V d → beta B V ≤ beta A V) ↔
      ∃ H, Reserve H V d ∧ support H V ⊆ support A V ∧
        ∀ G, Reserve G V d → beta G V ≤ beta H V := by sorry

theorem cap (h : MaximalReserve H V d) (hs : ∑ x ∈ V, d x = 2*m)
    (hd : ∀ x ∈ V, d x ≤ D) :
    holes H V ≤ 3*first V d m D := by sorry

theorem maximum_capped (hs : ∑ x ∈ V, d x = 2*m) (hd : ∀ x ∈ V, d x ≤ D) (t : ℕ) :
    (∃ A, Realizes A V d ∧ t ≤ beta A V) ↔
    ∃ H, Reserve H V d ∧ holes H V ≤ 3*first V d m D ∧ t ≤ beta H V := by sorry

theorem mark_count (ha : Undirected A) (V : Finset ℕ) (j : ℕ) :
    (∑ x ∈ V, (absent A V x).card.choose j) ≤ (j+1)*(excluded A V j).card := by sorry

theorem exclusions (ha : Undirected A) (hv : V.Nonempty) (J : Finset ℕ)
    (hj : ∀ j ∈ J, 0 < j ∧ 2*(j+1) < V.card) :
    2*(beta A V + ∑ j ∈ J, (excluded A V j).card) + 2 ≤ 2^V.card := by sorry

theorem small_shores (hh : Simple H) (hn : 9 ≤ V.card) :
    2*(3*beta H V + 3*holes H V + (∑ x ∈ V, (absent H V x).card.choose 2) +
        3*(excluded H V 3).card)+6 ≤ 3*2^V.card := by sorry

theorem lower_deficit (h : Realizes A V d) (hs : ∑ x ∈ V, d x = 2*m)
    (hd : ∃ x ∈ V, d x = D) (hn : 7 ≤ V.card) :
    3*beta A V + 3*first V d m D + second V d m D ≤ 3*(2^(V.card-1)-1) := by sorry

end HakimiBondsChallenge
