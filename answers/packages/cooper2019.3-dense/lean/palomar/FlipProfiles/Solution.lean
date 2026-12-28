module

public import FlipProfiles.Main

public section
open Finset Filter Topology
open scoped Classical
open FlipProfiles

namespace FlipProfilesChallenge

theorem cut (a b c w : Bool) :
    cross a c + cross b w ≤ cross a b + cross c w + 2 * cross b c := by
  exact FlipProfiles.cut a b c w

theorem thinning (m v : ℕ → ℝ) (q : ℝ) (hq : 1/2 ≤ q) (hu : q ≤ 1)
    (hv : v 0 = 0) (hm : ∀ i, 0 ≤ m i) (hs : ∀ i, m (i+1) = q*m i)
    (hb : ∀ i, v (i+1) ≤ q^2*v i + 2*(1-q)*m i) (i : ℕ) :
    v i ≤ 4*m i := by
  exact FlipProfiles.thinning m v q hq hu hv hm hs hb i

theorem pivot {V : Type} (P Q : Finset V) (f : V → ℝ) (b c l : ℝ)
    (hc : P.card = Q.card) (hs : (∑ i ∈ P, f i) - (∑ i ∈ Q, f i) = l*(c-b)) :
    (∑ i ∈ P, ∑ j ∈ Q, change (f i) b c (f j)) =
      -2*(P.card:ℝ)*l*(b-c)^2 := by
  exact FlipProfiles.pivot P Q f b c l hc hs

theorem energy {V : Type} [Fintype V] (G : V → V → ℝ) (u : V → ℝ) (d m : ℝ)
    (hs : ∀ i j, G i j = G j i) (hd : ∀ i, ∑ j, G i j = d)
    (hu : ∀ i, ∑ j, G i j*u j = m*u i) (hn : ∑ i, (u i)^2 = 1) :
    (∑ i, ∑ j, G i j*(u i-u j)^2) = 2*(d-m) := by
  exact FlipProfiles.energy G u d m hs hd hu hn

theorem increment (a b c w : ℝ) (h : a^2+b^2+c^2+w^2 ≤ 1) :
    (change a b c w)^2 ≤ 4*(a^2+b^2+c^2+w^2) := by
  exact FlipProfiles.increment a b c w h

theorem transform (a x y : ℝ) (ha : 4 ≤ a) (hx : 0 ≤ x) (hy : -2 ≤ y) :
    (a/(a+x))^2*y - 2/a*y^2 ≤ scale a (x+y) - scale a x ∧
      |scale a (x+y) - scale a x| ≤ 2*|y| := by
  exact FlipProfiles.transform a x y ha hx hy

theorem lower (x z : ℕ → ℝ) (q b : ℝ) (hq : 0 ≤ q)
    (h : ∀ i, q*x i - (1-q)*b + z i ≤ x (i+1)) (t : ℕ) :
    q^t*x 0 - (1-q^t)*b + noise q z t ≤ x t := by
  exact FlipProfiles.lower x z q b hq h t

theorem fluctuation {I : Type} [Fintype I] (p : I → ℝ) (z : I → ℕ → ℝ)
    (q v : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1) (hv : 0 ≤ v)
    (ho : ∀ t, ∑ i, p i * noise q (z i) t * z i t = 0)
    (hb : ∀ t, ∑ i, p i * (z i t)^2 ≤ v) (t : ℕ) :
    (1-q) * (∑ i, p i * (noise q (z i) t)^2) ≤ v := by
  exact FlipProfiles.fluctuation p z q v hq hu hv ho hb t

theorem witness {V : Type} (M : V → V) (hi : Function.Involutive M)
    (hf : ∀ x, M x ≠ x) (a b c w : V) (h : adj M a b) :
    legal M a b c w ↔ c = M a ∧ w = M b := by
  exact FlipProfiles.witness M hi hf a b c w h

theorem classSum (A : ℕ → ℝ) (k n : ℕ) (h0 : A 0 ≤ 0)
    (hs : ∀ m : ℕ, m ≤ n → 0 < m → ∃ r : ℕ, 0 < r ∧ r ≤ m ∧ r ≤ k ∧
      A m ≤ (r:ℝ)*((r:ℝ)-1)/2 - ((m:ℝ)-r) + A (m-r)) :
    A n ≤ (n:ℝ)*((k:ℝ)-1)/2 := by
  exact FlipProfiles.classSum A k n h0 hs

theorem layer {I : Type} [Fintype I] (c a x : ℝ) (f : I → ℝ)
    (hx : x ≠ 0) (hm : ∀ i, |f i| ≤ |x|) (he : c*x = a*x + ∑ i, f i) :
    |c-a| ≤ (Fintype.card I:ℝ) := by
  exact FlipProfiles.layer c a x f hx hm he

theorem projection {I : Type} [Fintype I] (p u w f : I → ℝ) (r y e : ℝ)
    (hu : ∑ i, p i*(u i)^2 ≤ r)
    (hw : ∑ i, p i*w i*f i ≤ e)
    (hy : ∑ i, p i*(u i+w i)*f i = y) :
    (∑ i, p i*(u i-f i)^2) ≤ r + (∑ i, p i*(f i)^2) - 2*(y-e) := by
  exact FlipProfiles.projection p u w f r y e hu hw hy

theorem stability {I : Type} [Fintype I] (p D : I → ℝ) (X : I → ℕ)
    (f : ℕ → ℝ) (r : ℕ) (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, r ≤ i → 1 ≤ f i) :
    |deficit p D - ∑ k ∈ range r, atom p X k * loss (f k)| ≤
      ∑ i, p i * |D i - f (X i)| := by
  exact FlipProfiles.stability p D X f r hp hf

theorem profile {I : ℕ → Type} [∀ n, Fintype (I n)]
    (p D : ∀ n, I n → ℝ) (X : ∀ n, I n → ℕ)
    (f a : ℕ → ℝ) (r : ℕ) (hp : ∀ n i, 0 ≤ p n i)
    (hf : ∀ i, r ≤ i → 1 ≤ f i)
    (ha : ∀ k, Tendsto (fun n => atom (p n) (X n) k) atTop (𝓝 (a k)))
    (hd : Tendsto (fun n => ∑ i, p n i * |D n i - f (X n i)|) atTop (𝓝 0)) :
    Tendsto (fun n => deficit (p n) (D n)) atTop (𝓝 (∑ k ∈ range r, a k * loss (f k))) := by
  exact FlipProfiles.profile p D X f a r hp hf ha hd

end FlipProfilesChallenge
