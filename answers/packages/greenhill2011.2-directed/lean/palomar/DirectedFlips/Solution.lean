module

public import DirectedFlips.Main

public section
open Finset
open scoped Classical
open DirectedFlips

namespace DirectedFlipsChallenge

theorem obstruction {V : Type} (f : V → V) (a b : V) (h : a ≠ b)
    (hr : ∃ i : ℕ, f^[i] b = a) :
    ¬ ∃ j : ℕ, (exchange f a b)^[j] a = b := by
  exact DirectedFlips.obstruction f a b h hr

theorem localConnected {V : Type} (G H : V → V → Prop) (b c x y : V)
    (hg : Connected G) (hp : H b c ∨ H c b)
    (hb : H b y) (hc : H c x)
    (hk : ∀ i j, G i j → H i j ∨ (i = b ∧ j = x) ∨ (i = c ∧ j = y)) :
    Connected H := by
  exact DirectedFlips.localConnected G H b c x y hg hp hb hc hk

theorem recover (m : ℕ) (xs : List (ℕ × List ℕ)) (h : segments m xs) :
    records m (xs.flatMap (fun z => z.1 :: z.2)) = xs.map Prod.fst := by
  exact DirectedFlips.recover m xs h

theorem splice {V : Type} (x : V) (w u v : List V)
    (hu : w.Sublist u) (hv : w.Sublist v) :
    (arrows x u \ arrows x v).card ≤
      2 * (u.length - w.length) + (v.length - w.length) := by
  exact DirectedFlips.splice x w u v hu hv

theorem reserve (d m r : ℤ) (hd : 2 ≤ d) (hm : 3 ≤ m)
    (he : d*m ≤ 1+(m-1)+2*(d-1)+r) : 0 < r := by
  exact DirectedFlips.reserve d m r hd hm he

theorem common {V : Type} [Fintype V] [DecidableEq V] (B C : Finset V)
    (b c : V) (hbc : b ≠ c) (hb : b ∉ B ∪ C) (hc : c ∉ B ∪ C)
    (hd : Fintype.card V ≤ B.card + C.card + 1) :
    (B ∩ C).Nonempty := by
  exact DirectedFlips.common B C b c hbc hb hc hd

theorem outside {V : Type} [DecidableEq V] (B Z : Finset V) (z x b : V)
    (he : B.card = Z.card) (hz : z ∈ B) (hx : x ∈ B) (h : z ≠ x)
    (nz : z ∉ Z) (nx : x ∉ Z) :
    ∃ t ∈ Z, t ∉ B ∧ t ≠ b := by
  exact DirectedFlips.outside B Z z x b he hz hx h nz nx

theorem saturation {V : Type} [Fintype V] [DecidableEq V] (A : V → Finset V)
    (d : ℕ) (b c x : V) (hbc : b ≠ c) (hb : b ∉ A b) (hc : c ∉ A c)
    (hx : x ∈ A b) (hn : x ∉ A c) (hxc : x ≠ c)
    (hr : ∀ i, (A i).card = d) (hi : ∀ t, (column A t).card = d)
    (hne : (A b ∩ A c).Nonempty)
    (hs : ∀ z ∈ A b ∩ A c, (A b ∪ A c).erase z ⊆ A z) :
    (A b ∩ A c).card + 1 = d ∧ ∀ t ∈ A x, t ∉ A b ∪ A c := by
  exact DirectedFlips.saturation A d b c x hbc hb hc hx hn hxc hr hi hne hs

theorem codes {I V T : Type} [Fintype I] [Fintype V] [Fintype T] (r : ℕ)
    (X : I → V → V → Bool) (Y : V → V → Bool) (tag : I → T)
    (h : ∀ i, Close r (X i) Y)
    (hin : ∀ i j, X i = X j → tag i = tag j → i = j) :
    Fintype.card I ≤ Fintype.card V ^ r * 2^(r*r) * Fintype.card T := by
  exact DirectedFlips.codes r X Y tag h hin

theorem route {I J : Type} [Fintype I] [Fintype J] (k B : ℕ)
    (w : I → Fin k → J) (x : I → ℝ) (z : J → ℝ)
    (ht : ∀ i, x i = ∑ a, z (w i a))
    (hb : ∀ j, z j ≠ 0 → uses w j ≤ B) :
    cost x ≤ (k:ℝ)*B * cost z := by
  exact DirectedFlips.route k B w x z ht hb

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
  exact DirectedFlips.transfer h ι a b u v k B w t ht hr hp hf hb f hz

end DirectedFlipsChallenge
