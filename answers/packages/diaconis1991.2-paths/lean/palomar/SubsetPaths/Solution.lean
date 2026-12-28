module

public import SubsetPaths.Main

public section
open Finset
open scoped Classical
open SubsetPaths

namespace SubsetPathsChallenge

theorem floorBound {Q E : Type} [Fintype Q] [Fintype E] (path : Q → Finset E)
    (d : Q → ℕ) (B : ℕ) (hd : ∀ q, d q ≤ (path q).card)
    (hu : ∀ e, load path e ≤ B) :
    ∑ q, (d q)^2 ≤ Fintype.card E * B := by
  exact SubsetPaths.floorBound path d B hd hu

theorem moments (k b : ℕ) :
    (∑ j ∈ range (k+2), j * shell (k+1) (b+1) j) = (k+1) * (k+b+1).choose (k+1) ∧
    (∑ j ∈ range (k+2), j^2 * shell (k+1) (b+1) j) = (k+1) * (b+1) * (k+b).choose k := by
  exact SubsetPaths.moments k b

theorem orientations (d : ℕ) (p : ℕ → ℝ) (h1 : p 1 = 0)
    (h2 : p (d+1) = 0) (h3 : p (d+2) = 0)
    (hs : ∀ z ≤ d, p z * (d-(z:ℝ)) * (d-(z:ℝ)-1) = p (z+2) * ((z:ℝ)+2)^2) :
    ∑ z ∈ range (d+1), p z * tally d z = (d:ℝ) * ∑ z ∈ range (d+1), p z := by
  exact SubsetPaths.orientations d p h1 h2 h3 hs

theorem orbit {H : Type} [Fintype H] (v : ℕ → H → ℝ) (ρ : ℝ)
    (h0 : ∀ i, |v 0 i| ≤ 1)
    (hc : ∀ j, ∑ i, (v (j+1) i)^2 ≤ ρ^2 * ∑ i, (v j i)^2)
    (j : ℕ) (i : H) : (v j i)^2 ≤ (ρ^2)^j * Fintype.card H := by
  exact SubsetPaths.orbit v ρ h0 hc j i

theorem product {Ω X Y : Type} {σ : Ω → X → Y} {f g : Ω → ℝ}
    {d e : ℕ} {b c : ℝ} (hf : Cost σ d b f) (hg : Cost σ e c g) :
    Cost σ (d+e) (b*c) (fun w => f w * g w) := by
  exact SubsetPaths.product hf hg

theorem transfer {Ω X Y : Type} [Fintype Ω] {σ : Ω → X → Y} {p q : Ω → ℝ}
    {s d : ℕ} {ε b : ℝ} {f : Ω → ℝ}
    (hm : Mix σ p q s ε) (hf : Cost σ d b f) (hd : d ≤ s) :
    |avg q f - avg p f| ≤ b * ε := by
  exact SubsetPaths.transfer hm hf hd

theorem comparison {Ω X Y : Type} [Fintype Ω] {σ : Ω → X → Y}
    {p q D J M x : Ω → ℝ} {t : ℕ} {a b c m ε : ℝ}
    (hm : 0 < m) (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 ≤ q w)
    (hj : ∀ w, 0 ≤ J w ∧ J w ≤ 1) (hM : ∀ w, 2 ≤ M w)
    (hx : ∀ w, x w = 1 - 4 * M w / m)
    (hd : Cost σ 4 a D) (hJ : Cost σ 4 b J) (hX : Cost σ 2 c x)
    (hmix : Mix σ p q (4*t+4) ε) :
    |avg q (score D J M) - avg p (score D J M)| ≤
      (a + 8/m * (b * ∑ i ∈ range (2*t), c^i) + c^(2*t)) * ε +
      avg p (fun w => (x w)^(2*t)) := by
  exact SubsetPaths.comparison hm hp hq hj hM hx hd hJ hX hmix

theorem propagate {Ω : Type} [Fintype Ω] {p D J M f : Ω → ℝ} {y ε δ : ℝ}
    (hp : ∀ w, 0 ≤ p w) (hs : ∑ w, p w = 1) (hd : 0 ≤ δ)
    (hj : ∀ w, 0 ≤ J w ∧ J w ≤ 1)
    (hf : ∀ w, J w ≠ 0 → |f w - 2/M w| ≤ δ)
    (he : |avg p (score D J M) - y| ≤ ε) :
    |avg p (fun w => D w + J w * f w) - y| ≤ δ + ε := by
  exact SubsetPaths.propagate hp hs hd hj hf he

theorem extract {Ω B C : Type} [Fintype Ω] [AddGroup B] [Fintype B]
    (data : Ω → C) (seed : Ω → B) (f : C → B → ℝ)
    (ht : ∀ b, ∃ τ : Equiv.Perm Ω, ∀ w, data (τ w) = data w ∧ seed (τ w) = seed w + b) :
    (Fintype.card B : ℝ) * (∑ w, f (data w) (seed w)) = ∑ w, ∑ b, f (data w) b := by
  exact SubsetPaths.extract data seed f ht

theorem aggregate {I : Type} [Fintype I] (u v : I → ℝ) (s : Finset I)
    {ε δ B : ℝ} (hu : ∀ i, 0 ≤ u i) (he : 0 ≤ ε) (hb : 0 ≤ B)
    (hs : ∑ i ∈ sᶜ, u i ≤ δ * ∑ i, u i)
    (hc : ∀ i ∈ s, |v i - u i| ≤ ε * u i)
    (ht : ∀ i ∈ sᶜ, |v i - u i| ≤ B * u i) :
    |∑ i, v i - ∑ i, u i| ≤ (ε + B * δ) * ∑ i, u i := by
  exact SubsetPaths.aggregate u v s hu he hb hs hc ht

theorem drift (k b j : ℝ) (hk : k ≠ 0) (hb : b ≠ 0) (hn : k+b ≠ 0) :
    ((k-j)*(b-j)-j^2) / (k*b) = (k+b) / (k*b) * (k*b / (k+b) - j) := by
  exact SubsetPaths.drift k b j hk hb hn

theorem radial {X : Type} [Fintype X] (s : Finset X) (π f : X → ℝ) (P : X → X → ℝ)
    (g μ : ℝ) (hn : ∑ i, π i = 1) (hm : ∑ i, π i * f i = μ)
    (hr : ∀ i j, π i * P i j = π j * P j i)
    (hd : ∀ i, ∑ j, P i j * (f j - f i) = g * (μ - f i))
    (hs : ∀ i ∈ s, ∀ j ∈ sᶜ, P i j ≠ 0 → f j - f i = 1) :
    ∑ i ∈ s, ∑ j ∈ sᶜ, π i * P i j =
      g * ∑ i ∈ s, ∑ j ∈ sᶜ, π i * π j * (f j - f i) := by
  exact SubsetPaths.radial s π f P g μ hn hm hr hd hs

theorem rounding {Q E I : Type} [Fintype Q] [Fintype E] [Fintype I]
    (block : I → Q) (A : E → I → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hA : ∀ e i, 0 ≤ A e i) (hc : ∀ i, ∑ e, A e i ≤ T)
    (S : Finset I) (p : I → ℝ) (hp : ∀ i ∈ S, 0 < p i)
    (hs : ∀ q, ∑ i ∈ S, (if block i = q then p i else 0) = 1) :
    ∃ R ⊆ S, (∀ q, (R.filter fun i => block i = q).card = 1) ∧
      ∀ e, ∑ i ∈ R, A e i ≤ (∑ i ∈ S, A e i * p i) + T := by
  exact SubsetPaths.rounding block A T hT hA hc S p hp hs

theorem roundedPaths {Q E I : Type} [Fintype Q] [Fintype E] [Fintype I]
    (block : I → Q) (path : I → Finset E) (k : ℕ) (hl : ∀ i, (path i).card ≤ k)
    (p : I → ℝ) (hp : ∀ i, 0 < p i)
    (hs : ∀ q, ∑ i, (if block i = q then p i else 0) = 1) :
    ∃ R : Finset I, (∀ q, (R.filter fun i => block i = q).card = 1) ∧
      ∀ e, (∑ i ∈ R, if e ∈ path i then ((path i).card:ℝ) else 0) ≤
        (∑ i, (if e ∈ path i then ((path i).card:ℝ) else 0) * p i) + (k:ℝ)^2 := by
  exact SubsetPaths.roundedPaths block path k hl p hp hs

end SubsetPathsChallenge
