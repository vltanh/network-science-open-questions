module

public import Renewal.Scales

public section
open Finset
open Renewal
open scoped Classical

namespace RenewalChallenge

theorem density {I : Type} [Fintype I] (w f : I → ℝ) (a : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hf : ∀ i, f i ≤ 1) (he : 2*a ≤ ∑ i, w i * f i) :
    a ≤ ∑ i ∈ univ.filter (fun i => a ≤ f i), w i := by
  exact Renewal.density w f a hw hn hf he

theorem averaged {I : Type} [Fintype I] (w u v : I → ℝ) (N s : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hn : 0 ≤ N) (hs : 0 ≤ s)
    (hi : ∑ i, w i * (u i ^ s * v i ^ s) =
      (∑ i, w i * u i ^ s) * (∑ i, w i * v i ^ s)) :
    (∑ i ∈ univ.filter (fun i => N ≤ u i * v i), w i) * N ^ s ≤
      (∑ i, w i * u i ^ s) * (∑ i, w i * v i ^ s) := by
  exact Renewal.averaged w u v N s hw hu hv hn hs hi

theorem walls {I : Type} (S : Finset I) (d w : I → ℝ) (M E D : ℝ)
    (hm : 0 ≤ M) (hw : ∀ i ∈ S, 1 ≤ w i)
    (hd : ∀ i ∈ S, d i ≤ 2 * w i + M)
    (ht : D ≤ E + ∑ i ∈ S, d i) :
    D - E ≤ (2 + M) * ∑ i ∈ S, w i := by
  exact Renewal.walls S d w M E D hm hw hd ht

theorem crossing {I : Type} (S : Finset I) (p w : I → ℝ) (c m : ℝ)
    (hc : 0 ≤ c) (hm : m ≤ ∑ i ∈ S, w i) (hp : ∀ i ∈ S, 0 ≤ p i)
    (hb : ∀ i ∈ S, p i ≤ Real.exp (-(c * w i))) :
    ∏ i ∈ S, p i ≤ Real.exp (-(c * m)) := by
  exact Renewal.crossing S p w c m hc hm hp hb

theorem mesh {I J Ω : Type} [Fintype J] [Nonempty J]
    (S : Finset I) (c : I → J) (A : Finset Ω) (w : Ω → ℝ)
    (E : Ω → Finset I) (k : ℕ) (p : ℝ)
    (hw : ∀ x ∈ A, 0 ≤ w x) (he : ∀ x ∈ A, E x ⊆ S)
    (hk : ∀ x ∈ A, Fintype.card J * k ≤ (E x).card)
    (hp : 0 ≤ p)
    (hb : ∀ t ∈ groups S c k, (∑ x ∈ A.filter (fun x => t ⊆ E x), w x) ≤ p^k) :
    ∑ x ∈ A, w x ≤ ((S.card : ℝ) * p)^k := by
  exact Renewal.mesh S c A w E k p hw he hk hp hb

theorem moments (q : ℕ → ℝ) (a : ℝ) (ha : 0 < a) (hq : stretched q a)
    (m : ℕ) : Summable (fun n : ℕ => (n : ℝ)^m * q n) := by
  exact Renewal.moments q a ha hq m

theorem slower (q : ℕ → ℝ) (a : ℝ) (ha : 0 < a) (hb : a < 1)
    (hq : stretched q a) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, Real.exp (-(c*n)) < q n := by
  exact Renewal.slower q a ha hb hq c hc

end RenewalChallenge
