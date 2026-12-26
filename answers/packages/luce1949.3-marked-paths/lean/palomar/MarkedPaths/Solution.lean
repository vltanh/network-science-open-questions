module

public import MarkedPaths.Sharp

public section

open MarkedPaths

namespace MarkedPathsChallenge

variable {V A : Type*} [Ring A] [DecidableEq V] [Fintype V] (X : Matrix V V A)
  (H : ℕ → Matrix V V A)

theorem complement (t : ℕ) : paths X t ∅ = X ^ t - redundant X t := by
  exact MarkedPaths.complement X t

theorem diagonal (t : ℕ) (i : V) :
    redundant X (t + 1) i i = (X ^ (t + 1)) i i := by
  exact MarkedPaths.diagonal X t i

theorem saturation (t : ℕ) (ht : Fintype.card V ≤ t) : redundant X t = X ^ t := by
  exact MarkedPaths.saturation X t ht

theorem left_step (t : ℕ) (S : Finset V) (i j : V) :
    paths X (t + 1) S i j =
      (X * (paths X t (S.erase i) - paths X t (insert i S))) i j := by
  exact MarkedPaths.left_step X t S i j

theorem right_step (t : ℕ) (S : Finset V) (i j : V) :
    paths X (t + 1) S i j =
      ((paths X t (S.erase j) - paths X t (insert j S)) * X) i j := by
  exact MarkedPaths.right_step X t S i j

theorem one_sided (t : ℕ) (i j : V) :
    redundant X (t + 1) i j =
      (X * redundant X t) i j + (X * paths X t {i}) i j := by
  exact MarkedPaths.one_sided X t i j

theorem drop_ends (t : ℕ) (S : Finset V) (i j : V) :
    paths X t ((S.erase i).erase j) i j = paths X t S i j := by
  exact MarkedPaths.drop_ends X t S i j

theorem overfull (t : ℕ) (S : Finset V) (i j : V)
    (hi : i ∉ S) (hj : j ∉ S) (h : t < S.card) :
    paths X (t + 1) S i j = 0 := by
  exact MarkedPaths.overfull X t S i j hi hj h

theorem lookup_correct (N t : ℕ) (hist : ∀ k ≤ t, H k = redundant X k)
    (S : Finset V) (i j : V) (hs : S.card + t ≤ N) :
    lookup (table X H N t) S i j = paths X t S i j := by
  exact MarkedPaths.lookup_correct X H N t hist S i j hs

theorem mask_bound (N t : ℕ) (S : Finset V) (h : (N - 1) / 2 < S.card) :
    table X H N t S = 0 := by
  exact MarkedPaths.mask_bound X H N t S h

theorem prediction (n : ℕ) (hist : ∀ k ≤ n, H k = redundant X k) :
    redundant X (n + 1) = predict X H n := by
  exact MarkedPaths.prediction X H n hist

theorem double_eq (t : ℕ) (i j : V) :
    double X t i j = if i = j then 0 else (X * paths X t {i, j} * X) i j := by
  exact MarkedPaths.double_eq X t i j

theorem correction_eq (t : ℕ) (hist : ∀ k ≤ t, H k = redundant X k) :
    correction X H t = double X t := by
  exact MarkedPaths.correction_eq X H t hist

theorem full_formula (t : ℕ) (hist : ∀ k ≤ t + 1, H k = redundant X k) (i j : V) :
    redundant X (t + 2) i j = if i = j then (X ^ (t + 2)) i i
    else (X * H (t + 1) + H (t + 1) * X - X * H t * X - correction X H t) i j := by
  exact MarkedPaths.full_formula X H t hist i j

theorem isolate_eq (t : ℕ) (a : V) :
    paths (isolate X a) (t + 1) ∅ = paths X (t + 1) ∅ - paths X (t + 1) {a} := by
  exact MarkedPaths.isolate_eq X t a

theorem deletion_formula (t : ℕ) (i j : V) :
    redundant X (t + 2) i j =
      (X ^ (t + 2) - X * ((isolate X i) ^ (t + 1) -
        redundant (isolate X i) (t + 1))) i j := by
  exact MarkedPaths.deletion_formula X t i j

theorem complete_entry (t : ℕ) (S : Finset V) (i j : V) (hc : S.card < t)
    (hi : i ∉ S) (hj : j ∉ S) (hne : i ≠ j) (hq : t + 1 ≤ Fintype.card V) :
    paths (complete V) t S i j =
      (((t - 1).factorial * (Fintype.card V - 2 - S.card).choose (t - 1 - S.card) : ℕ) : ℤ) := by
  exact MarkedPaths.complete_entry t S i j hc hi hj hne hq

theorem sharp_loss (H : ℕ → Matrix V V ℤ) (t r : ℕ) (hr : 0 < r) (ht : r < t) (hq : t + r + 1 ≤ Fintype.card V)
    (hist : ∀ k ≤ t + r - 1, H k = redundant (complete V) k)
    (i j : V) (hij : i ≠ j) :
    redundant (complete V) (t + r) i j - pruned (complete V) H t r i j =
      (-1) ^ (r - 1) * ((Fintype.card V - 2).descFactorial r : ℕ) *
      (((t - 1).factorial * (Fintype.card V - 2 - r).choose (t - 1 - r) : ℕ) : ℤ) := by
  exact MarkedPaths.sharp_loss H t r hr ht hq hist i j hij

theorem sharp_ne (H : ℕ → Matrix V V ℤ) (t r : ℕ) (hr : 0 < r) (ht : r < t) (hq : t + r + 1 ≤ Fintype.card V)
    (hist : ∀ k ≤ t + r - 1, H k = redundant (complete V) k)
    (i j : V) (hij : i ≠ j) :
    redundant (complete V) (t + r) i j ≠ pruned (complete V) H t r i j := by
  exact MarkedPaths.sharp_ne H t r hr ht hq hist i j hij

end MarkedPathsChallenge
