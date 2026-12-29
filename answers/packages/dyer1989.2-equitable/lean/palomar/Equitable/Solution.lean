module

public import Equitable.Counting

public section
open Finset
open Equitable
open scoped Classical

namespace EquitableChallenge

theorem centerBound (J : Type) [Fintype J] (x y : J → ℝ) (p b : ℝ)
    (hp : 0 ≤ p) (hx : p * Fintype.card J ≤ ∑ j, x j)
    (hy : p * Fintype.card J ≤ ∑ j, y j)
    (hc : dotRow x y ≤ p^2 * Fintype.card J + b) :
    dotRow (fun j => x j - p) (fun j => y j - p) ≤ b := by
  exact Equitable.centerBound J x y p b hp hx hy hc

theorem energy (I J : Type) [Fintype J] (A : I → J → ℝ)
    (S : Finset I) (m b : ℝ) (hm : 0 ≤ m)
    (h : ∀ i j, dotRow (A i) (A j) ≤ b + if i = j then m else 0) :
    ∑ j, (col A S j)^2 ≤ S.card * m + (S.card : ℝ)^2 * b := by
  exact Equitable.energy I J A S m b hm h

theorem rectangle (I J : Type) [Fintype J] (A : I → J → ℝ)
    (S : Finset I) (T : Finset J) (m b : ℝ) (hm : 0 ≤ m)
    (h : ∀ i j, dotRow (A i) (A j) ≤ b + if i = j then m else 0) :
    (excess A S T)^2 ≤ T.card * (S.card * m + (S.card : ℝ)^2 * b) := by
  exact Equitable.rectangle I J A S T m b hm h

theorem scale (k t r m b E z : ℝ) (hk : 0 ≤ k) (hr : k ≤ r) (hrm : r ≤ m)
    (ht : t ≤ r) (hb : 1 ≤ b) (he : 0 ≤ E) (hE : E^2 = 2*b*m)
    (hz : z^2 ≤ t * (k*m + k^2*b)) : |z| ≤ E*r := by
  exact Equitable.scale k t r m b E z hk hr hrm ht hb he hE hz

theorem localGap (m k u v q d : ℝ) (hk : 0 < k)
    (hc : k < m * (u+v-2*q)/2 + 1)
    (ha : k*(m*(u+v-2*q)-2*(k-1)) ≤ d) : 0 < d := by
  exact Equitable.localGap m k u v q d hk hc ha

theorem largeGap (m k u v p E d : ℝ) (hm : 0 < m) (hk : 0 < k)
    (hs : 2*k ≤ m) (hc : 7*E < k*(u+v-2*p)/2)
    (he : 0 ≤ E) (ha : k*(m-k)*(u+v-2*p)-7*m*E ≤ d) : 0 < d := by
  exact Equitable.largeGap m k u v p E d hm hk hs hc he ha

theorem margin (m k u v p q E d : ℝ) (hm : 0 < m) (hk : 0 < k)
    (hs : 2*k ≤ m) (hp : p ≤ q) (he : 0 ≤ E)
    (hc : 4*E < m*((u+v-2*q)/2-(q-p)))
    (ha : k*m*(u+v-2*q)-k^2*(u+v-2*p)-4*k*E ≤ d) : 0 < d := by
  exact Equitable.margin m k u v p q E d hm hk hs hp he hc ha

theorem obstruction (x g B z : ℝ) (hx : 0 < x) (hs : x ≤ 2*g)
    (hb : B ≤ 4*g) (hz : 7*z < x*(1-x)*B) (hp : 0 ≤ B) :
    7*z < 8*g^2 := by
  exact Equitable.obstruction x g B z hx hs hb hz hp

theorem switched (m k u v p q E a c a' c' i j l d : ℝ)
    (hm : 0 < m) (hk : 0 < k) (hs : 2*k ≤ m) (hp : p ≤ q) (he : 0 ≤ E)
    (hc : 4*E < m*((u+v-2*q)/2-(q-p)))
    (ha : k*m*u ≤ a) (hb : k*m*v ≤ c)
    (hd : a' ≤ k*m*q) (hf : c' ≤ k*m*q)
    (hi : i ≤ k^2*u + k*E) (hj : j ≤ k^2*v + k*E)
    (hl : k^2*p - k*E ≤ l) (h : d = a+c-i-j-a'-c'+2*l) : 0 < d := by
  exact Equitable.switched m k u v p q E a c a' c' i j l d hm hk hs hp he hc ha hb hd hf hi hj hl h

theorem sampleErrors (I : Type) (F N : Finset I) (f : I → ℝ) (z : ℝ) (b : ℕ)
    (he : F.card = N.card) (ho : ∀ i ∈ F, ∀ j ∈ N, f j ≤ f i)
    (hf : (F.filter (fun i => z ≤ f i)).card ≤ b)
    (hn : (N.filter (fun j => f j < z)).card ≤ b) : F.card ≤ b := by
  exact Equitable.sampleErrors I F N f z b he ho hf hn

theorem blockTest (a c p d u v w : ℝ) (ha : u*p ≤ a) (hc : v*p ≤ c)
    (hp : 0 < p) (he : d ≤ 2*w*p) (hg : 2*w < u+v) :
    d < a+c := by
  exact Equitable.blockTest a c p d u v w ha hc hp he hg

theorem contaminated (x y a b h : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : a ≤ h) (hb : b ≤ h) :
    a*y + b*x ≤ h*(x+y) := by
  exact Equitable.contaminated x y a b h hx hy ha hb

theorem pivot (m p q a b w z i e : ℝ)
    (hw : w = a*p+b*q) (hz : z = a*q+b*p+i)
    (hg : |(a-b)*(p-q)-m*(p-q)^2| ≤ e)
    (hi : m*(p-q)^2 + 3*e < i) : w+e < z-e := by
  exact Equitable.pivot m p q a b w z i e hw hz hg hi

theorem tiltedCounts (m p q s : ℝ) (hm : 0 < m)
    (h : (1/2-s)*(m*(m-1)*p) = (1/2+s)*(m^2*q)) :
    m*(p-q) = p + 2*s*((m-1)*p+m*q) := by
  exact Equitable.tiltedCounts m p q s hm h

theorem transfer (V : Type) [Fintype V] (N M W : V → ℝ) (r s : ℝ)
    (hr : 0 ≤ r) (hs : 0 < s) (hw : ∀ v, 0 ≤ W v)
    (he : ∀ v, N v ≤ M v) (hc : s * (∑ v, M v) ≤ ∑ v, N v)
    (ha : ∑ v, M v * W v ≤ r * ∑ v, M v) :
    s * (∑ v, N v * W v) ≤ r * ∑ v, N v := by
  exact Equitable.transfer V N M W r s hr hs hw he hc ha

end EquitableChallenge
