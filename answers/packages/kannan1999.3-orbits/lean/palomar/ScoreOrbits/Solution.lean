module

public import ScoreOrbits.Moments

public section
open Finset
open ScoreOrbits
open scoped Classical

namespace ScoreOrbitsChallenge

theorem differences {I : Type} [Fintype I] (a : I → ℝ) (n w g : ℝ)
    (hn : (Fintype.card I : ℝ) = n) (ha : ∑ i, a i = 0)
    (hw : ∑ i, (a i)^2 = w) (hg : ∑ i, (a i)^4 = g) :
    (∑ i, ∑ j, (a i - a j)^2) = 2*n*w ∧
    (∑ i, ∑ j, (a i - a j)^4) = 2*n*g + 6*w^2 := by
  exact ScoreOrbits.differences a n w g hn ha hw hg

theorem jumps {I : Type} [Fintype I] [DecidableEq I] (a : I → ℝ) (n m N w : ℝ)
    (hn : (Fintype.card I : ℝ) = n) (hN : n*m = N)
    (ha : ∑ i, a i = 0) (hw : ∑ i, (a i)^2 = w) :
    let p := fun i j => (m+a i)*(m-a j)
    let d := fun i j => if i = j then 0 else 8-4*(a i-a j)
    (∑ i, ∑ j, p i j * d i j) = 8*(N^2 - n*m^2 + w) - 8*N*w ∧
    (∑ i, ∑ j, p i j * (d i j)^2) =
      64*(N^2 - n*m^2 + w) - 128*N*w + 32*N*m*w + 32*w^2 := by
  exact ScoreOrbits.jumps a n m N w hn hN ha hw

theorem regression {I : Type} [Fintype I] (p : I → I → ℝ) (q z f : I → ℝ) (l : ℝ)
    (hs : ∀ i j, p i j = p j i)
    (hd : ∀ i, ∑ j, p i j * (z j - z i) = -l * q i * z i) :
    (∑ i, ∑ j, p i j * (z j-z i) * (f j-f i)) =
      2*l * ∑ i, q i * z i * f i := by
  exact ScoreOrbits.regression p q z f l hs hd

theorem flipPair {V : Type} [DecidableEq V] (A B : Finset V) (s : V → ℝ) (j : ℕ)
    (T : Board V) (x y : V) (hd : Disjoint A B) (hx : x ∈ A) (hy : y ∈ B)
    (hl : layer A B s j T) (hf : forward T x y) :
    layer A B s (j+1) (turn x y T) ∧ back (turn x y T) x y ∧
      turn y x (turn x y T) = T := by
  exact ScoreOrbits.flipPair A B s j T x y hd hx hy hl hf

theorem outSteps {V : Type} [DecidableEq V] (A B : Finset V) (s : V → ℝ) (n : ℝ)
    (j : ℕ) (T : Board V) (hr : room A B s n) (hl : layer A B s j T)
    (hj : 256 * (j:ℝ) ≤ n) :
    n^2 ≤ 64 * ∑ x ∈ A, ∑ y ∈ B, (if forward T x y then (1:ℝ) else 0) := by
  exact ScoreOrbits.outSteps A B s n j T hr hl hj

theorem backSteps {V : Type} [DecidableEq V] (A B : Finset V) (s : V → ℝ)
    (j : ℕ) (T : Board V) (hl : layer A B s j T) :
    (∑ x ∈ A, ∑ y ∈ B, (if back T x y then (1:ℝ) else 0)) = (j:ℝ)^2 := by
  exact ScoreOrbits.backSteps A B s j T hl

theorem rare {V : Type} [DecidableEq V] (A B : Finset V) (s : V → ℝ) (n : ℝ)
    (F : ℕ → Finset (Board V)) (k : ℕ) (hd : Disjoint A B) (hr : room A B s n)
    (hF : ∀ j T, T ∈ F j ↔ layer A B s j T) (hk : 256 * (k:ℝ) ≤ n) :
    1024^k * ((F 0).card : ℝ) ≤ (F k).card := by
  exact ScoreOrbits.rare A B s n F k hd hr hF hk

theorem excess {I : Type} [Fintype I] (q u : I → ℝ) (d : ℝ)
    (hd : 0 ≤ d) (hu : ∀ i, 0 ≤ u i) (hp : ∑ i, u i = 1) (hq : ∑ i, q i = 1)
    (hm : ∀ i, q i ≤ (1+d) * u i) :
    distance u q ≤ d := by
  exact ScoreOrbits.excess q u d hd hu hp hq hm

theorem lower {I S : Type} [Fintype I] [Fintype S] [DecidableEq S]
    (f : I → S) (w : S → ℝ) (E : Finset I) (q u r : I → ℝ) (b : ℝ)
    (hb : 0 ≤ b) (hq : ∀ i, 0 ≤ q i) (hw : ∀ i, r i = w (f i) * q i)
    (he : ∀ s, (∑ i ∈ E with f i = s, q i) ≤ b * ∑ i with f i = s, q i) :
    (∑ i ∈ E, (u i - q i)) ≤ distance u r + b * distance r u + b * distance u q := by
  exact ScoreOrbits.lower f w E q u r b hb hq hw he

theorem budget (n t m f b h c z : ℕ) (ht : t ≤ n) (hm : 2*m+n = n^2)
    (hf : 2*f+n+2*n*t = n^2+t^2+t) (hb : 3*b ≤ m + 2*f)
    (hk : 3*(h+c)+1 ≤ n+3*z) :
    (h+c)*t + b ≤ m+n*z := by
  exact ScoreOrbits.budget n t m f b h c z ht hm hf hb hk

theorem cancel (h c t m b : ℕ) (ha : (h+c)*t + b ≤ m) :
    ticket h c t m b = (1-1/(2:ℝ)^h) * (1/2)^m := by
  exact ScoreOrbits.cancel h c t m b ha

theorem uniform (G : Type) {X : Type} [Group G] [MulAction G X] [Fintype G] [Fintype X]
    (x : X) (t b : G → ℕ) (h c m : ℕ)
    (ha : ∀ (y : MulAction.orbit G x) (g : MulAction.stabilizer G (y:X)),
      (h+c)*t g + b g ≤ m) :
    (∑ y : MulAction.orbit G x, ∑ g : MulAction.stabilizer G (y:X),
      ticket h c (t g) m (b g)) =
      Fintype.card G * ((1-1/(2:ℝ)^h) * (1/2)^m) := by
  exact ScoreOrbits.uniform G x t b h c m ha

end ScoreOrbitsChallenge
