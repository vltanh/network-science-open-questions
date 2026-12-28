module

public import OrbitCuts.Main

public section
open Finset
open scoped Classical
open OrbitCuts

namespace OrbitCutsChallenge

theorem invariant {X E : Type} [Fintype X] (p : X → ℝ) (R : X → X → E → ℝ)
    (e f : E) (σ : Equiv.Perm X) (hp : ∀ x, p (σ x) = p x)
    (hs : ∀ x y, R (σ x) (σ y) f = R x y e) : load p R e = load p R f := by
  exact OrbitCuts.invariant p R e f σ hp hs

theorem orbitBound {X E I : Type} [Fintype X] [Fintype E] [Nonempty E]
    (p : X → ℝ) (R : X → X → E → ℝ) (o : E → I)
    (S : Finset X) (T : Finset E) (L : ℝ)
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1)
    (hs : 0 < mass p S) (hh : mass p S ≤ 1/2) (hl : 0 < L)
    (hc : ∀ x y, (if separated S x y then (1:ℝ) else 0) ≤ ∑ e ∈ T, R x y e)
    (he : ∀ e f, o e = o f → load p R e = load p R f)
    (hb : ∀ e, (Fintype.card E:ℝ) * (∑ f ∈ orbit o e, load p R f) ≤
      L * (orbit o e).card) :
    (1 - mass p S) / L ≤ conductance p S T ∧ 1 / (2*L) ≤ conductance p S T := by
  exact OrbitCuts.orbitBound p R o S T L hp hn hs hh hl hc he hb

theorem shareBound {X E I : Type} [Fintype X] [Fintype E] [Nonempty E]
    (p : X → ℝ) (R : X → X → E → ℝ) (o : E → I)
    (S : Finset X) (T : Finset E) (D a : ℝ)
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1)
    (hs : 0 < mass p S) (hh : mass p S ≤ 1/2) (hd : 0 < D) (ha : 0 < a)
    (hc : ∀ x y, (if separated S x y then (1:ℝ) else 0) ≤ ∑ e ∈ T, R x y e)
    (hr : ∀ x y e, 0 ≤ R x y e) (hD : ∀ x y, ∑ e, R x y e ≤ D)
    (he : ∀ e f, o e = o f → ∃ σ : Equiv.Perm X, (∀ x, p (σ x) = p x) ∧
      ∀ x y, R (σ x) (σ y) f = R x y e)
    (hb : ∀ e, a * Fintype.card E ≤ (orbit o e).card) :
    a / (2*D) ≤ conductance p S T := by
  exact OrbitCuts.shareBound p R o S T D a hp hn hs hh hd ha hc hr hD he hb

theorem hamming {J A : Type} [Fintype J] [Nonempty J]
    (ha : rich A) (x y : J → A) (n : ℕ) (hn : 2 ≤ n) (hl : hd x y ≤ n) :
    Steps (fun u v => hd u v = 1) n x y := by
  exact OrbitCuts.hamming ha x y n hn hl

theorem diameter {J A B C : Type} [Fintype J] [Nonempty A] [Nonempty B] [Nonempty C]
    (V : (J → B) × C → (J → B) × C → Prop) (ha : rich A) (hb : rich B)
    (hj : 2 ≤ Fintype.card J) :
    (∀ x y : (J → A) × (J → B) × C, Steps (combined V) (Fintype.card J) x y) ∧
      ∃ x y : (J → A) × (J → B) × C, ∀ n, Steps (combined V) n x y → Fintype.card J ≤ n := by
  exact OrbitCuts.diameter V ha hb hj

theorem oddWalk (l n : ℕ) (s w : ℤ) (ho : n % 2 = 1)
    (hs : s % 2 = (n:ℤ) % 2) (hb : -(n:ℤ) ≤ s ∧ s ≤ n)
    (hw : s = w*l) : l ≤ n := by
  exact OrbitCuts.oddWalk l n s w ho hs hb hw

theorem cancel (a b c : ℕ → ℕ) (hc : c 0 = 1)
    (he : weave a c = weave b c) : a = b := by
  exact OrbitCuts.cancel a b c hc he

theorem separate (a b u v c : ℕ → ℕ) (n : ℕ) (hn : n % 2 = 0)
    (ha : 0 < a n) (hb : b 0 = 1) (hc : c 0 = 1)
    (hu : ∀ k ≤ n, k % 2 = 0 → u k = 0)
    (hv : ∀ k ≤ n, k % 2 = 1 → v k = 0) :
    weave (weave a b) c ≠ weave (weave u v) c := by
  exact OrbitCuts.separate a b u v c n hn ha hb hc hu hv

theorem parameters (D b N : ℕ) (hd : 2 ≤ D) (hb : 0 < b) (hn : 0 < N)
    (a ε : ℝ) (ha : 0 < a) (he : 0 < ε) :
    ∃ q r : ℕ, 3 ≤ q ∧ 3 ≤ r ∧
      horizontal D q r N = vertical D r b ∧
      2*D*(q-1)*N < (q-2)*(r-2)*N ∧
      upper a q < a/2 + ε := by
  exact OrbitCuts.parameters D b N hd hb hn a ε ha he

theorem halfCut (D q r N b B t : ℝ) (hd : 0 < D) (hq : 1 < q) (hr : 1 < r)
    (hn : 0 < N) (hb : 0 < b) (hB : 0 < B) (ht : 0 < t)
    (he : D^2 * (q-1) * (r-1) * N = 2*b*t) :
    D * ((q+1)/2 * D * (r-1) * N) / (2*B*t) = upper (b/B) q := by
  exact OrbitCuts.halfCut D q r N b B t hd hq hr hn hb hB ht he

theorem rigid (n k v c : ℝ) (hn : 8 ≤ n) (hk : 0 < k) (hs : 2*k ≤ n)
    (hv : k*(n-4) ≤ v) (hc : v - k*(k-1) ≤ c) :
    1/4 ≤ c/v := by
  exact OrbitCuts.rigid n k v c hn hk hs hv hc

theorem copies (D q b N : ℕ) (hd : 2 ≤ D) (hq : 4 ≤ q) (hb : 0 < b) (hn : 5 ≤ N) :
    ∃ c r : ℕ, 0 < c ∧ 4 ≤ r ∧
      horizontal D q r (c*N) = vertical D r b ∧
      2*D*(q-1)*(c*N) < (q-2)*(r-2)*(c*N) := by
  exact OrbitCuts.copies D q b N hd hq hb hn

theorem mode (D q r a h v : ℝ) (hd : 2 ≤ D) (hq : 4 ≤ q) (hr : 4 ≤ r)
    (ha : 0 ≤ a) (hb : a ≤ 1/2) (hh : h ≤ 1) (hv : v ≤ 1)
    (hm : v ≤ 1/(r-1) ∨ h = 0 ∨ h ≤ 1-q/(D*(q-1))) :
    a*h+(1-a)*v ≤ 1-a*q/(D*(q-1)) := by
  exact OrbitCuts.mode D q r a h v hd hq hr ha hb hh hv hm

theorem indicator {X I : Type} [Fintype X] [Fintype I]
    (p : X → ℝ) (P : X → X → ℝ) (S : Finset X) (u : I → X → ℝ) (w c : I → ℝ) (g : ℝ)
    (hs : 0 < mass p S) (ht : mass p S ≤ 1/2) (hg : 0 ≤ g)
    (hp : ∀ x, ∑ y, P x y = 1)
    (hu : ∀ x, (if x ∈ S then (1:ℝ) else 0) = mass p S + ∑ i, c i * u i x)
    (hc : ∀ i, ∑ x ∈ S, p x * u i x = c i)
    (he : ∀ i x, ∑ y, P x y * u i y = w i * u i x)
    (hb : ∀ i, w i ≤ 1-g) :
    g/2 ≤ (∑ x ∈ S, p x * ∑ y ∈ Sᶜ, P x y) / mass p S := by
  exact OrbitCuts.indicator p P S u w c g hs ht hg hp hu hc he hb

end OrbitCutsChallenge
