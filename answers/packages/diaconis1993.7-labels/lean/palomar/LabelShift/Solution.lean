module

public import LabelShift.Comparison

public section
open Finset
open LabelShift
open scoped Classical

namespace LabelShiftChallenge

theorem split {Ω E : Type} [Fintype Ω] [Fintype E] (M : Moves Ω E)
    (w : E → ℝ) (f : Ω → ℝ) :
    term M w (fun k => k) f = form M.go w f + term M w double f := by
  exact LabelShift.split M w f

theorem collision {Ω E : Type} [Fintype Ω] [Fintype E] (M : Moves Ω E)
    (w : E → ℝ) (f : Ω → ℝ) (hw : ∀ e, 0 ≤ w e) :
    form M.go w f ≤ tensor M w f := by
  exact LabelShift.collision M w f hw

theorem congestion {Ω E I J : Type} [Fintype Ω] [Fintype E] [Fintype I] [Fintype J]
    (τ : E → Equiv.Perm Ω) (ρ : J → Equiv.Perm Ω) (σ : J → I → E)
    (π : J → I → Equiv.Perm Ω) (w : E → ℝ) (C : ℝ) (f : Ω → ℝ)
    (hr : Routes τ ρ σ π) (hc : ∀ e, load σ e ≤ C * w e) :
    form ρ (fun _ => 1) f ≤ C * form τ w f := by
  exact LabelShift.congestion τ ρ σ π w C f hr hc

theorem content {I : Type} [Fintype I] (n r j : ℕ) (D : Diagram I n j) (hj : j ≤ r) :
    2 * j * price n r ≤ twice D := by
  exact LabelShift.content n r j D hj

theorem universal {Ω E I : Type} [Fintype Ω] [Fintype E] [Fintype I]
    (M : Moves Ω E) (w : E → ℝ) (f : Ω → ℝ) (n r j : ℕ) (D : Diagram I n j)
    (Λ N : ℝ) (hw : ∀ e, 0 ≤ w e) (hj : j ≤ r) (hl : 0 ≤ Λ) (hn : 0 ≤ N)
    (ht : tensor M w f ≤ j * Λ * N) :
    price n r * form M.go w f ≤ Λ * (twice D / 2 : ℝ) * N := by
  exact LabelShift.universal M w f n r j D Λ N hw hj hl hn ht

theorem tight (n r p : ℕ) (hp : p = min r (n / 2)) :
    2 * p * price n r = n * p + boxes (n - p) p 1 := by
  exact LabelShift.tight n r p hp

theorem lower {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (H K S N D : V → ℝ) (a v b z : ℝ) (i j k : ℕ)
    (ha : 0 ≤ a) (hd : ∀ x, x ≠ 0 → 0 < D x)
    (hh : ∀ x, a * K x ≤ H x)
    (hi : Level K N i v) (hj : Level (scaled S N (a*v)) D j b)
    (hk : Level (H + S) D k z) (h : i + j ≤ k) : b ≤ z := by
  exact LabelShift.lower H K S N D a v b z i j k ha hd hh hi hj hk h

theorem upper {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (H K S N D : V → ℝ) (a v b z : ℝ) (i j k : ℕ)
    (ha : 0 ≤ a) (hd : ∀ x, x ≠ 0 → 0 < D x)
    (hh : ∀ x, H x ≤ a * K x)
    (hi : Level K N i v) (hj : Level (scaled S N (a*v)) D j b)
    (hk : Level (H + S) D k z) (h : k + Module.finrank ℝ V ≤ i + j + 1) : z ≤ b := by
  exact LabelShift.upper H K S N D a v b z i j k ha hd hh hi hj hk h

theorem homogeneous {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (K N : V → ℝ) (s d v : ℝ) (i : ℕ) (hd : 0 < d) (hi : Level K N i v) :
    Level (fun x => K x + s * N x) (fun x => d * N x) i ((v+s)/d) := by
  exact LabelShift.homogeneous K N s d v i hd hi

theorem obstruction {Ω E I J : Type} [Fintype Ω] [Fintype E] [Fintype I] [Fintype J]
    (σ : J → I → E) (π : J → I → Equiv.Perm Ω) (w : E → ℝ) (p C : ℝ)
    (f : Ω → ℝ) (g : E → Ω → ℝ) (a : J → I → Ω → ℝ) (t : J → Ω → ℝ)
    (ht : ∀ x, 4 * p * f x ^ 2 ≤ ∑ j, t j x ^ 2)
    (ha : ∀ j i x, a j i x ^ 2 ≤ 1)
    (hr : ∀ j x, t j x = ∑ i, a j i x * g (σ j i) (π j i x))
    (hc : ∀ e, load σ e ≤ C * w e) :
    4 * p * (∑ x, f x ^ 2) ≤ C * (∑ e, w e * ∑ x, g e x ^ 2) := by
  exact LabelShift.obstruction σ π w p C f g a t ht ha hr hc

end LabelShiftChallenge
