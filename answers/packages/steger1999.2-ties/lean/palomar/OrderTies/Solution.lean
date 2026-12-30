module

public import OrderTies.Boxes

public section
open Finset Filter
open OrderTies
open scoped Classical

namespace OrderTiesChallenge

theorem orderEntropy {Ω : Type} [Fintype Ω] (W : Ω → ℝ) (Z : ℝ)
    (hw : ∀ x, 0 < W x) (hz : 0 < Z) (ha : ∑ x, W x = Fintype.card Ω * Z) :
    (∑ x, W x) * Real.log Z ≤ ∑ x, W x * Real.log (W x) := by
  exact OrderTies.orderEntropy W Z hw hz ha

theorem pinBound {Ω I : Type} [Fintype Ω] [Fintype I]
    (p : Ω → ℝ) (f : Ω → I) (i : I) (K : ℝ)
    (exchange : ∀ j, ∃ s : Equiv.Perm Ω, (∀ x, f x = i ↔ f (s x) = j) ∧
      ∀ x, f x = i → p x ≤ K * p (s x)) :
    Fintype.card I * fibre p f i ≤ K * ∑ x, p x := by
  exact OrderTies.pinBound p f i K exchange

theorem markSum {I T : Type} [Fintype I] [Fintype T] [DecidableEq I]
    (charge : (I → T) → ℝ) (cost : I → T → ℝ) (b : I → ℝ) (K : ℝ)
    (hk : 0 ≤ K) (hn : ∀ i t, 0 ≤ cost i t)
    (h : ∀ a, charge a ≤ K * ∏ i, cost i (a i))
    (tail : ∀ i, ∑ t, cost i t ≤ b i) :
    ∑ a, charge a ≤ K * ∏ i, b i := by
  exact OrderTies.markSum charge cost b K hk hn h tail

theorem wordTransport {V E C : Type} (s : Equiv.Perm V) (p : Equiv.Perm E)
    (inc inc' cut cut' : V × E → Prop) (r r' : E → ℕ) (tag tag' : V × E → C)
    (rank : ∀ e, r' (p e) = r e)
    (safe : ∀ v e, (inc (v,e) ∧ ¬ cut (v,e)) ↔
      (inc' (s v,p e) ∧ ¬ cut' (s v,p e)))
    (tags : ∀ v e, inc (v,e) → ¬ cut (v,e) → tag' (s v,p e) = tag (v,e))
    (w : List (Letter V E)) (hw : allowed inc cut r w) :
    let w' := w.map (Letter.move s p)
    allowed inc' cut' r' w' ∧ weight w' = weight w ∧ marks tag' w' = marks tag w ∧
      w'.map (Letter.move s.symm p.symm) = w := by
  exact OrderTies.wordTransport s p inc inc' cut cut' r r' tag tag' rank safe tags w hw

theorem dyadicLoss {I : Type} [Fintype I] (c k f : I → ℕ) (b : ℕ)
    (h : ∀ i, c i ≤ k i)
    (forward : ∀ i, b < c i → ∃ j, f i < f j ∧ c i ≤ k j)
    (r : I) : k r + ∑ i, c i ≤ (∑ i, k i) + b := by
  exact OrderTies.dyadicLoss c k f b h forward r

theorem switchGap {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (A : Finset X) (B : Finset Y) (u : X → ℝ) (v : Y → ℝ) (f : X → Y) (g : Y → X)
    (forward : ∀ x ∈ A, f x ∈ B) (back : ∀ y ∈ B, g y ∈ A)
    (left : ∀ x ∈ A, g (f x) = x) (right : ∀ y ∈ B, f (g y) = y)
    (same : ∀ x ∈ A, u x = v (f x)) (low high : ℝ)
    (hl : low ≤ ∑ x ∈ Aᶜ, u x) (hh : ∑ y ∈ Bᶜ, v y ≤ high) :
    low - high ≤ (∑ x, u x) - ∑ y, v y := by
  exact OrderTies.switchGap A B u v f g forward back left right same low high hl hh

theorem completeCoupling {I J : Type} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (a : I → J → ℝ) (d : ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1)
    (row : ∀ i, ∑ j, a i j ≤ p i) (col : ∀ j, ∑ i, a i j ≤ q j)
    (hd : 0 < d) (mass : ∑ i, ∑ j, a i j = 1 - d) :
    (∀ i j, a i j ≤ fill p q a d i j) ∧
    (∀ i, ∑ j, fill p q a d i j = p i) ∧ (∀ j, ∑ i, fill p q a d i j = q j) := by
  exact OrderTies.completeCoupling p q a d hp hq row col hd mass

theorem orderedSums {J : Type} [Fintype J] [LinearOrder J] (w : ℝ) (f g : J → ℝ)
    (hn : ∀ j, 0 ≤ g j) (h : ahead w f g) : (∑ j, f j) + w < ∑ j, g j := by
  exact OrderTies.orderedSums w f g hn h

theorem boxBound {I Ω J : Type} [Fintype I] [Fintype Ω] [Fintype J] [LinearOrder J]
    (p : I → ℝ) (μ base : Ω → ℝ) (Y : Ω → I → J → ℝ) (good : Ω → Prop)
    (x w B ε F : ℝ) (hb : 0 ≤ B) (cap : ∀ i, p i ≤ B)
    (hn : ∀ o, 0 ≤ μ o) (ht : ∑ o, μ o = 1)
    (steps : ∀ o, good o → ∀ i j, 0 ≤ Y o i j)
    (split : ∀ o, good o → ∀ i l, i ≠ l →
      ahead w (Y o i) (Y o l) ∨ ahead w (Y o l) (Y o i))
    (approx : F ≤ ε + ∑ i, p i * (∑ o, if hit base Y good x w o i then μ o else 0)) :
    F ≤ ε + B := by
  exact OrderTies.boxBound p μ base Y good x w B ε F hb cap hn ht steps split approx

theorem pairBound {G : Type} [Fintype G] (p u z : G → ℝ) (w C b : ℝ)
    (hp : ∀ g, 0 ≤ p g) (one : ∑ g, p g = 1) (hc : 0 ≤ C)
    (dom : ∀ g, p g ≤ C * u g) (small : ∀ x, window u z x (2*w) ≤ b) :
    ∑ g, p g * window p z (z g - w) (2*w) ≤ C * b := by
  exact OrderTies.pairBound p u z w C b hp one hc dom small

theorem windowCap {G : Type} [Fintype G] (u z : G → ℝ) (x w B ε : ℝ)
    (hb : 0 ≤ B) (rep : represented u z w B ε) : window u z x w ≤ ε + B := by
  exact OrderTies.windowCap u z x w B ε hb rep

theorem pairLimit {G : ℕ → Type} [∀ n, Fintype (G n)]
    (p u z : ∀ n, G n → ℝ) (w : ℕ → ℝ) (C : ℝ) (hc : 0 < C)
    (hp : ∀ᶠ n in atTop, ∀ g, 0 ≤ p n g)
    (ht : ∀ᶠ n in atTop, ∑ g, p n g = 1)
    (dom : ∀ᶠ n in atTop, ∀ g, p n g ≤ C * u n g)
    (rep : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, represented (u n) (z n) (2*w n) η η) :
    Tendsto (fun n => ∑ g, p n g * window (p n) (z n) (z n g - w n) (2*w n))
      atTop (nhds 0) := by
  exact OrderTies.pairLimit p u z w C hc hp ht dom rep

end OrderTiesChallenge
