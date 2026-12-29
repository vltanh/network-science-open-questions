module

public import Band.Layout

public section
open Finset
open Band
open scoped Classical

namespace BandChallenge

theorem cancellation (m u h z : ℕ) :
    variation m u (u+h) z ≤ 2 * (m:ℝ) ∧ variation m u (u+h) z ≤ 2 * (h:ℝ) := by
  exact Band.cancellation m u h z

theorem saving (m u h z : ℕ) (ε y : ℝ) (hm : 0 < m) (he : 0 < ε)
    (hy : 0 < y) (hp : 1 ≤ ε*m*y^9) :
    variation m u (u+h) z ^ 3 ≤
      (2*(m:ℝ)^2*ε*y^15)^3 * (ε*h)^2 := by
  exact Band.saving m u h z ε y hm he hy hp

theorem orientation (near : Fin 6 → Fin 6)
    (hn : ∀ i, near i ≠ i) :
    3 ≤ (univ.filter (fun i => near i < i)).card ∨
    3 ≤ (univ.filter (fun i => i < near i)).card := by
  exact Band.orientation near hn

theorem packing {V : Type} [Fintype V] (w : List V → V → ℝ) (b : ℝ)
    (hw : ∀ p x, 0 ≤ w p x) (hb : 0 ≤ b) (hs : ∀ p, ∑ x, w p x ≤ b)
    (k : ℕ) (p : List V) : (∑ x : Fin k → V, cost w p x) ≤ b^k := by
  exact Band.packing w b hw hb hs k p

theorem sixth {V Ω : Type} [Fintype V] [Fintype Ω]
    (B : Ω → V → ℕ) (u v : ℕ) (w : List V → V → ℝ) (b H : ℝ)
    (hw : ∀ p x, 0 ≤ w p x) (hb : 0 ≤ b) (hs : ∀ p, ∑ x, w p x ≤ b)
    (hr : 0 ≤ H) (σ : Equiv.Perm (Fin 6 → V))
    (ht : ∀ x : Fin 6 → V, (∑ o, ∏ i, delta (B o) u v (x i)) ≤
      H * (cost w [] x + cost w [] (σ x))) :
    (∑ o, link (B o) (u,v) ^ 6) ≤ 2*H*b^6 := by
  exact Band.sixth B u v w b H hw hb hs hr σ ht

theorem chaining {V Ω : Type} [Fintype V] [Fintype Ω] [Nonempty Ω]
    (B : Ω → V → ℕ) (S : ℕ → Finset (ℕ × ℕ)) (J : ℕ) (A : ℝ)
    (ha : 0 < A) (hr : ∀ o, Routes (B o) S J)
    (he : ∀ j < J, ∑ o, energy B S j o ≤ (Fintype.card Ω:ℝ)*A^6*(1/2)^j) :
    ∃ o, ∀ x : V, load (B o) (B o x) ≤ 4*A := by
  exact Band.chaining B S J A ha hr he

theorem ordering {V : Type} [Fintype V] (bin : V → ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hb : ∀ x, load bin (bin x) ≤ a) : Layout bin a := by
  exact Band.ordering bin a ha hb

theorem layout {V Ω : Type} [Fintype V] [Fintype Ω] [Nonempty Ω]
    (B : Ω → V → ℕ) (S : ℕ → Finset (ℕ × ℕ)) (J : ℕ) (A C : ℝ)
    (ha : 0 < A) (hc : 0 < C) (hr : ∀ o, Routes (B o) S J)
    (hs : ∀ j < J, ((S j).card : ℝ) ≤ C*256^j)
    (hm : ∀ j < J, ∀ e ∈ S j, C*(256:ℝ)^(2*j)*(∑ o, link (B o) e ^ 6) ≤
        (Fintype.card Ω : ℝ)*A^6) :
    ∃ o, Layout (B o) (4*A) := by
  exact Band.layout B S J A C ha hc hr hs hm

end BandChallenge
