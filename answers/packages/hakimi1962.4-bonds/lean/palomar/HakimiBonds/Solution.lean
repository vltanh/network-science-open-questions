module

public import HakimiBonds.Optimizers

public section

open Finset HakimiBonds
open scoped Classical

namespace HakimiBondsChallenge

variable {V : Finset ℕ} {A B H : Adj} {d : ℕ → ℕ} {C : Finset Pair} {m t D : ℕ}

theorem bond_iff_minimal :
    C ∈ bonds A V ↔ Separates A V C ∧ ∀ D ⊆ C, Separates A V D → D = C := by
  exact HakimiBonds.bond_iff_minimal

theorem beta_mono (h : support H V ⊆ support A V) : beta H V ≤ beta A V := by
  exact HakimiBonds.beta_mono h

theorem support_bound (A : Adj) (V : Finset ℕ) : (support A V).card ≤ beta A V := by
  exact HakimiBonds.support_bound A V

theorem beta_upper (A : Adj) (hv : V.Nonempty) : 2 * beta A V + 2 ≤ 2 ^ V.card := by
  exact HakimiBonds.beta_upper A hv

theorem sparse {V : Finset ℕ} {d : ℕ → ℕ} {m : ℕ}
    (hs : ∑ z ∈ V, d z = 2*m) (hd : ∀ z ∈ V, d z ≤ m) :
    ∃ A, Realizes A V d ∧ beta A V ≤ V.card := by
  exact HakimiBonds.sparse hs hd

theorem minimum_test (V : Finset ℕ) (d : ℕ → ℕ) (t : ℕ) :
    (∃ A, Realizes A V d ∧ beta A V ≤ t) ↔
      ∃ A, Realizes A V d ∧ (support A V).card ≤ t := by
  exact HakimiBonds.minimum_test V d t

theorem minimizer_iff (h : Realizes A V d) :
    (∀ B, Realizes B V d → beta A V ≤ beta B V) ↔
      beta A V = (support A V).card ∧
      ∀ B, Realizes B V d → (support A V).card ≤ (support B V).card := by
  exact HakimiBonds.minimizer_iff h

theorem reserve_iff (hh : Simple H) :
    Reserve H V d ↔ ∃ A, Realizes A V d ∧ support H V ⊆ support A V := by
  exact HakimiBonds.reserve_iff hh

theorem maximum_test (V : Finset ℕ) (d : ℕ → ℕ) (t : ℕ) :
    (∃ A, Realizes A V d ∧ t ≤ beta A V) ↔
    ∃ H, Reserve H V d ∧ t ≤ beta H V := by
  exact HakimiBonds.maximum_test V d t

theorem intervals (hh : Simple H) (hs : ∑ x ∈ V, d x = 2*m) :
    Reserve H V d ↔ ∃ u, m + holes H V = V.card.choose 2 + u ∧
    ∀ x ∈ V, V.card-1 ≤ d x + (absent H V x).card ∧
      d x + (absent H V x).card ≤ V.card-1 + u := by
  exact HakimiBonds.intervals hh hs

theorem maximizer_iff (h : Realizes A V d) :
    (∀ B, Realizes B V d → beta B V ≤ beta A V) ↔
      ∃ H, Reserve H V d ∧ support H V ⊆ support A V ∧
        ∀ G, Reserve G V d → beta G V ≤ beta H V := by
  exact HakimiBonds.maximizer_iff h

theorem cap (h : MaximalReserve H V d) (hs : ∑ x ∈ V, d x = 2*m)
    (hd : ∀ x ∈ V, d x ≤ D) :
    holes H V ≤ 3*first V d m D := by
  exact HakimiBonds.cap h hs hd

theorem maximum_capped (hs : ∑ x ∈ V, d x = 2*m) (hd : ∀ x ∈ V, d x ≤ D) (t : ℕ) :
    (∃ A, Realizes A V d ∧ t ≤ beta A V) ↔
    ∃ H, Reserve H V d ∧ holes H V ≤ 3*first V d m D ∧ t ≤ beta H V := by
  exact HakimiBonds.maximum_capped hs hd t

theorem mark_count (ha : Undirected A) (V : Finset ℕ) (j : ℕ) :
    (∑ x ∈ V, (absent A V x).card.choose j) ≤ (j+1)*(excluded A V j).card := by
  exact HakimiBonds.mark_count ha V j

theorem exclusions (ha : Undirected A) (hv : V.Nonempty) (J : Finset ℕ)
    (hj : ∀ j ∈ J, 0 < j ∧ 2*(j+1) < V.card) :
    2*(beta A V + ∑ j ∈ J, (excluded A V j).card) + 2 ≤ 2^V.card := by
  exact HakimiBonds.exclusions ha hv J hj

theorem small_shores (hh : Simple H) (hn : 9 ≤ V.card) :
    2*(3*beta H V + 3*holes H V + (∑ x ∈ V, (absent H V x).card.choose 2) +
        3*(excluded H V 3).card)+6 ≤ 3*2^V.card := by
  exact HakimiBonds.small_shores hh hn

theorem lower_deficit (h : Realizes A V d) (hs : ∑ x ∈ V, d x = 2*m)
    (hd : ∃ x ∈ V, d x = D) (hn : 7 ≤ V.card) :
    3*beta A V + 3*first V d m D + second V d m D ≤ 3*(2^(V.card-1)-1) := by
  exact HakimiBonds.lower_deficit h hs hd hn

end HakimiBondsChallenge
