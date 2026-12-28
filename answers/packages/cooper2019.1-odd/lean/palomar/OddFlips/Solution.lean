module

public import OddFlips.Main

public section
open Finset
open scoped Classical
open OddFlips

namespace OddFlipsChallenge

theorem cancel {I : Type} [Fintype I] (a b : I → ℕ) (p : I ≃ I) (u : I)
    (h : ∀ i, i ≠ u → a i = b i) (hp : ∀ i, a i = b (p i)) :
    a u = b u := by
  exact OddFlips.cancel a b p u h hp

theorem recover (m : ℕ) (xs : List (ℕ × List ℕ)) (h : segments m xs) :
    records m (xs.flatMap (fun z => z.1 :: z.2)) = xs.map Prod.fst := by
  exact OddFlips.recover m xs h

theorem splice {V : Type} (x : V) (w u v : List V)
    (hu : w.Sublist u) (hv : w.Sublist v) :
    (arrows x u \ arrows x v).card ≤
      2 * (u.length - w.length) + (v.length - w.length) := by
  exact OddFlips.splice x w u v hu hv

theorem dense (d m b : ℤ) (hd : 100 ≤ d) (hm : d-18 ≤ m)
    (he : (d-19)*m ≤ 2*(b+m-1+20*d)) : 20 ≤ b := by
  exact OddFlips.dense d m b hd hm he

theorem sparse (d n m b : ℤ) (hd : 3 ≤ d) (hu : d < 100)
    (hn : 6000000 ≤ n) (hm : n ≤ 11*m)
    (he : d*m ≤ 2*(b+m-1+20*(d+1)*d)+20) :
    10*(2*d) ≤ b := by
  exact OddFlips.sparse d n m b hd hu hn hm he

theorem reserve {I : Type} (s : Finset I) (r k : ℕ) (bad : I → Finset I)
    (hr : 0 < r) (hb : ∀ i, (bad i).card ≤ r)
    (hi : ∀ i, i ∈ bad i) (hs : ∀ i j, i ∈ bad j → j ∈ bad i)
    (hc : k*r ≤ s.card) :
    ∃ t : Finset I, t ⊆ s ∧ t.card = k ∧
      ∀ i ∈ t, ∀ j ∈ t, i ≠ j → j ∉ bad i := by
  exact OddFlips.reserve s r k bad hr hb hi hs hc

theorem reversePath {V : Type} (L R : V → Prop) (b p c : V) (t : List V)
    (hp : L p) (hc : L c) (hb : R b) :
    Moves L R (b :: p :: (t ++ [c])) (c :: (t.reverse ++ [p,b])) := by
  exact OddFlips.reversePath L R b p c t hp hc hb

theorem detour {V : Type} (A B F : Finset V) (h : A.card = B.card)
    (hs : ((B \ A) ∩ F).card < (A \ B).card) :
    ∃ z ∈ B, z ∉ A ∧ z ∉ F := by
  exact OddFlips.detour A B F h hs

theorem codes {I V T : Type} [Fintype I] [Fintype V] [Fintype T] (r : ℕ)
    (X : I → V → V → Bool) (Y : V → V → Bool) (tag : I → T)
    (h : ∀ i, Close r (X i) Y)
    (hin : ∀ i j, X i = X j → tag i = tag j → i = j) :
    Fintype.card I ≤ Fintype.card V ^ r * 2^(r*r) * Fintype.card T := by
  exact OddFlips.codes r X Y tag h hin

theorem route {I J : Type} [Fintype I] [Fintype J] (k B : ℕ)
    (w : I → Fin k → J) (x : I → ℝ) (z : J → ℝ)
    (ht : ∀ i, x i = ∑ a, z (w i a))
    (hb : ∀ j, z j ≠ 0 → uses w j ≤ B) :
    cost x ≤ (k:ℝ)*B * cost z := by
  exact OddFlips.route k B w x z ht hb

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
  exact OddFlips.transfer h ι a b u v k B w t ht hr hp hf hb f hz

end OddFlipsChallenge
