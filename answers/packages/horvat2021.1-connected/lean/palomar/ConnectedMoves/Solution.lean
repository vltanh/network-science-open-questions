module

public import ConnectedMoves.Main

public section
open Finset
open scoped Classical
open ConnectedMoves

namespace ConnectedMovesChallenge

theorem cancel {I : Type} [Fintype I] (a b : I → ℕ) (p : I ≃ I) (u : I)
    (h : ∀ i, i ≠ u → a i = b i) (hp : ∀ i, a i = b (p i)) :
    a u = b u := by
  exact ConnectedMoves.cancel a b p u h hp

theorem recover (m : ℕ) (xs : List (ℕ × List ℕ)) (h : segments m xs) :
    records m (xs.flatMap (fun z => z.1 :: z.2)) = xs.map Prod.fst := by
  exact ConnectedMoves.recover m xs h

theorem splice {V : Type} (x : V) (w u v : List V)
    (hu : w.Sublist u) (hv : w.Sublist v) :
    (arrows x u \ arrows x v).card ≤
      2 * (u.length - w.length) + (v.length - w.length) := by
  exact ConnectedMoves.splice x w u v hu hv

theorem reversePath {V : Type} (L R : V → Prop) (b p c : V) (t : List V)
    (hp : L p) (hc : L c) (hb : R b) :
    Moves L R (b :: p :: (t ++ [c])) (c :: (t.reverse ++ [p,b])) := by
  exact ConnectedMoves.reversePath L R b p c t hp hc hb

theorem codes {I V T : Type} [Fintype I] [Fintype V] [Fintype T] (r : ℕ)
    (X : I → V → V → Bool) (Y : V → V → Bool) (tag : I → T)
    (h : ∀ i, Close r (X i) Y)
    (hin : ∀ i j, X i = X j → tag i = tag j → i = j) :
    Fintype.card I ≤ (Fintype.card V * Fintype.card V)^r * 2^r * Fintype.card T := by
  exact ConnectedMoves.codes r X Y tag h hin

theorem route {I J : Type} [Fintype I] [Fintype J] (k B : ℕ)
    (w : I → Fin k → J) (x : I → ℝ) (z : J → ℝ)
    (ht : ∀ i, x i = ∑ a, z (w i a))
    (hb : ∀ j, z j ≠ 0 → uses w j ≤ B) :
    cost x ≤ (k:ℝ)*B * cost z := by
  exact ConnectedMoves.route k B w x z ht hb

theorem transfer {S X I J : Type} [Fintype S] [Fintype X] [Fintype I] [Fintype J]
    (h : S → X) (ι : X → S) (a b : I → S) (u v : J → X)
    (k B : ℕ) (w : I → Fin k → J) (t : ℝ) (ht : 0 ≤ t)
    (hr : ∀ x, h (ι x) = x)
    (hp : ∀ g : S → ℝ, ∃ c, cost (fun i => g i - c) ≤
       t * cost (fun i => g (a i) - g (b i)))
    (hf : ∀ f : X → ℝ, ∀ i, f (h (a i)) - f (h (b i)) =
       ∑ j, (f (u (w i j)) - f (v (w i j))))
    (hb : ∀ j, u j ≠ v j → uses w j ≤ B)
    (f : X → ℝ) (hz : ∑ x, f x = 0) :
    cost f ≤ t * ((k:ℝ)*B) * cost (fun j => f (u j) - f (v j)) := by
  exact ConnectedMoves.transfer h ι a b u v k B w t ht hr hp hf hb f hz

theorem allocate {V : Type} [Fintype V] (b : V → ℤ) (P Q : Finset V)
    (hp : P.card ≤ 2) (hq : Q.card ≤ 2) (hd : Disjoint P Q)
    (hb : ∀ x, b x ≤ 1) (ht : ∑ x, b x = 4) :
    ∃ S : Finset V, P ⊆ S ∧ Disjoint S Q ∧
      ∑ x ∈ S, b x = 2 ∧ ∑ x ∈ Sᶜ, b x = 2 := by
  exact ConnectedMoves.allocate b P Q hp hq hd hb ht

theorem support {V : Type} (E : V → V → Prop) (U R : Finset V) (r : ℕ)
    (hR : R.card ≤ 8*r)
    (hd : ∑ x ∈ U, (row E U x).card ≤ 2*U.card + 2*r)
    (hs : ∀ x ∈ U, x ∉ R →
      ∃ (S : Finset V) (z : V), S ⊆ U ∧ 5 ≤ S.card ∧
        ∀ y ∈ S, x ≠ y → z ≠ y → E x y) :
    U.card ≤ 26*r := by
  exact ConnectedMoves.support E U R r hR hd hs

theorem split {V : Type} (E : V → V → Prop) (Z B : Finset V)
    (he : ∀ x y, E x y → E y x)
    (hz : Z.Nonempty) (hd : Disjoint Z B)
    (hc : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → E x y)
    (hf : ∀ x, x ∉ Z → x ∉ B → row E Z x = Z)
    (hp : ∀ x ∈ B, (row E Z x).Nonempty ∧ row E Z x ≠ Z)
    (hsub : ∀ x ∈ B, ∀ y, y ∉ Z → E x y → row E Z y ⊆ row E Z x)
    (hcomp : ∀ x ∈ B, (∃ y ∈ B, E x y) → ∀ w ∈ B,
      row E Z x ⊆ row E Z w ∨ row E Z w ⊆ row E Z x) :
    ∃ A L : Finset V, A ⊆ Z ∧ L ⊆ B ∧ Factor E A L := by
  exact ConnectedMoves.split E Z B he hz hd hc hf hp hsub hcomp

theorem forced {V : Type} [Fintype V] (X Y : V → V → ℤ) (p : V → ℤ)
    (hx : ∀ i j, X i j = X j i) (hy : ∀ i j, Y i j = Y j i)
    (hd : ∀ i, ∑ j, X i j = ∑ j, Y i j)
    (hs : ∀ i j, 0 ≤ (p i + p j)*(X i j - Y i j)) :
    ∀ i j, p i + p j ≠ 0 → X i j = Y i j := by
  exact ConnectedMoves.forced X Y p hx hy hd hs

end ConnectedMovesChallenge
