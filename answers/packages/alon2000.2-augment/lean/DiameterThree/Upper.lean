module

public import DiameterThree.Reach

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DiameterThree

variable {V : Type} [Fintype V]

private lemma combine (n m t D w s : ℕ) (h : n ≤ m+t)
    (hw : w + 2*(D+1)^2*n ≤ 2*(D+1)*s + 2*(D+1)^2*(m+t))
    (hs : s ≤ t*(D+1)) (ht : t^2 ≤ t + (D+1)^3*t + w) :
    n ≤ m + 1 + (D+3)*(D+1)^2 := by
  let M := D+1
  let B := 1 + (D+3)*M^2
  have z : t^2 + 2*M^2*n ≤ B*t + 2*M^2*(m+t) := by
    unfold B M
    linarith [Nat.mul_le_mul_left (2*(D+1)) hs]
  by_contra! bad
  have a : m+B < n := by unfold B M; omega
  have b : 2*M^2 ≤ B := by unfold B; nlinarith [Nat.zero_le (D*M^2)]
  have c : B < t := by omega
  have v : 2*M^2*(m+B) < 2*M^2*n :=
    Nat.mul_lt_mul_of_pos_left a (by unfold M; positivity)
  have q : 2*M^2*t + t*B ≤ t*t + 2*M^2*B := by
    obtain ⟨u, he⟩ := Nat.exists_eq_add_of_le c.le
    rw [he]
    linarith [Nat.mul_le_mul_right u (b.trans (show B ≤ B+u by omega))]
  linarith

/-- A cubic upper bound on the saving for every augmentation to diameter at most three. See `thm:upper`. -/
theorem upper (V : Type) [Fintype V] (G H : SimpleGraph V) (D : ℕ)
    (hd : Bounded G D) (hr : Three (G ⊔ H)) :
    Fintype.card V ≤ #H.edgeFinset + 1 + (D+3)*(D+1)^2 := by
  obtain ⟨X, hx, hx'⟩ := select V H
  obtain ⟨hc, hs, ht⟩ := coverage V G H D X hd hx hr
  obtain ⟨a, b⟩ := weighted V H _ _ hc
  rw [← hx'] at a b
  exact combine _ _ _ _ _ _ a b hs ht

end DiameterThree
