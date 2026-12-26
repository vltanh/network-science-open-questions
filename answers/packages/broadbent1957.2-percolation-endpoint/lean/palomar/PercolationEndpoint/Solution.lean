module

public import PercolationEndpoint.All

public section

open Finset PercolationEndpoint Relation Filter Topology

namespace PercolationEndpointChallenge

theorem unique_line (x : ℤ) (n : ℕ) : ∃! _f : LineWalk x n, True := by
  exact PercolationEndpoint.unique_line x n

theorem wet_line (x : ℤ) :
    WetLine x (fun _ ↦ True) = Set.range (fun n : ℕ ↦ x + n) := by
  exact PercolationEndpoint.wet_line x

theorem infinite_line (x : ℤ) : (WetLine x (fun _ ↦ True)).Infinite := by
  exact PercolationEndpoint.infinite_line x

theorem reachability {V E : Type*}
    (arc : E → V → V → Prop) (U H : E → Prop)
    (Z : E → Finset E) (eligible : E → Prop)
    (alt : ∀ e, eligible e → ∀ x y, arc e x y →
      ReflTransGen (steps arc (fun f ↦ f ∈ Z e)) x y) (x y : V) :
    ReflTransGen (steps arc (kept U H Z eligible)) x y ↔
      ReflTransGen (steps arc U) x y := by
  exact PercolationEndpoint.reachability arc U H Z eligible alt x y

theorem disjoint_witnesses {I E : Type*} [DecidableEq E]
    (s : Finset I) (Z : I → Finset E) (B : ℕ)
    (hn : ∀ i ∈ s, (Z i).Nonempty)
    (hb : ∀ i ∈ s, (s.filter fun j ↦ ¬ Disjoint (Z i) (Z j)).card ≤ B) :
    ∃ t ⊆ s, s.card ≤ B*t.card ∧
      ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (Z i) (Z j) := by
  exact PercolationEndpoint.disjoint_witnesses s Z B hn hb

theorem retention {B b j : ℕ} {γ : ℝ} (hB : 0 < B) (hc : b ≤ B*j)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (1-γ)^j ≤ (1-γ/B)^b := by
  exact PercolationEndpoint.retention hB hc hγ

theorem interpolation {a t s u : ℝ} {k : ℕ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hk : 0 < k) (h : t^k ≤ s*u^(k-1))
    (n b : ℕ) :
    t^n * a^b ≤ s^n * (a^k)^b + u^n := by
  exact PercolationEndpoint.interpolation ha ht hs hu hk h n b

theorem strict_block {f : ℕ → ℝ} (hn : ∀ n, 0 ≤ f n)
    (hm : ∀ i j, f (i+j) ≤ f i * f j) {N : ℕ} (hN : 0 < N) (hb : f N < 1) :
    Summable f := by
  exact PercolationEndpoint.strict_block hn hm hN hb

theorem growth_gap {C : ℝ → ℕ → ℝ} {r a : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (rep : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ n, ∃ l : ℕ, ∃ b : Fin l → ℕ,
      C z n = ∑ i, z^(b i) ∧
        ∀ y ∈ Set.Icc (0 : ℝ) 1, ∑ i, y^(b i) ≤ C y n)
    (sub : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ i j, C z (i+j) ≤ C z i * C z j)
    (base : ∀ u ∈ Set.Ioo (0 : ℝ) r, Summable fun n ↦ u^n * C 1 n)
    {N : ℕ} (hN : 0 < N) (zero : r^N * C 0 N < 1)
    (cont : ContinuousAt (fun z ↦ C z N) 0) :
    ∃ t ∈ Set.Ioo r 1, Summable fun n ↦ t^n * C a n := by
  exact PercolationEndpoint.growth_gap hr ha rep sub base hN zero cont

theorem bridge_series {r f g u v : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (h : f = u + r*v) (h' : g = v + r*u) :
    u = (f-r*g)/(1-r^2) := by
  exact PercolationEndpoint.bridge_series hr h h'

theorem endpoint_weights {C V I : Type*} [Fintype C] [Nonempty C]
    {color : V → C} {w : V → I → ℝ} {dest : V → I → V}
    {a : ℕ → V → I → ℝ} {f : ℕ → C → ℝ}
    (hc : Communicates color w dest)
    (hf : ∀ n c, 0 < f n c)
    (ha : ∀ n, Majorizes color (a n) dest (f n))
    (hw : ∀ x i, Tendsto (fun n ↦ a n x i) atTop (𝓝 (w x i))) :
    ∃ h : C → ℝ, ∃ b : ℝ, 0 < b ∧ (∀ c, b ≤ h c ∧ h c ≤ 1) ∧
       Majorizes color w dest h := by
  exact PercolationEndpoint.endpoint_weights hc hf ha hw

theorem harris {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {f g : (Fin n → Bool) → ℝ} (hf : Antitone f) (hg : Antitone g) :
    coinMean p n f * coinMean p n g ≤ coinMean p n (fun ω ↦ f ω * g ω) := by
  exact PercolationEndpoint.harris hp hf hg

theorem harris_family {n : ℕ} {p : ℝ} {I : Type*} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset I) (F : I → (Fin n → Bool) → ℝ)
    (hf : ∀ i ∈ s, Antitone (F i)) (h0 : ∀ i ∈ s, ∀ ω, 0 ≤ F i ω) :
    ∏ i ∈ s, coinMean p n (F i) ≤ coinMean p n (fun ω ↦ ∏ i ∈ s, F i ω) := by
  exact PercolationEndpoint.harris_family hp s F hf h0

theorem first_exit {I : Type*} {b p : ℝ} {k : ℕ} {h w u : I → ℝ}
    (s : Finset I) (hb : 0 < b) (hp : p < 1)
    (hh : ∀ i, b ≤ h i) (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) p)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (hprev : ∀ i, budget b p k * phi (u i) ≤ h i) :
    budget b p (k+1) * phi (1 - miss s (fun i ↦ w i * u i)) ≤
      ∑ i ∈ s, w i * h i := by
  exact PercolationEndpoint.first_exit s hb hp hh hw hu hprev

theorem exit_rate {V I : Type*} {p b : ℝ} {h : V → ℝ}
    {w : V → I → ℝ} {dest : V → I → V} {u : V → ℕ → ℝ}
    (H : ExitBound p b h w dest u) (x : V) (k : ℕ) :
    u x k ≤ 2*h x / (h x + b*(1+(1-p)*k)) := by
  exact PercolationEndpoint.exit_rate H x k

theorem no_infinite_exits {V I : Type*} {p b : ℝ} {h : V → ℝ}
    {w : V → I → ℝ} {dest : V → I → V} {u : V → ℕ → ℝ}
    (H : ExitBound p b h w dest u) (x : V) (v : ℝ)
    (hv : 0 ≤ v) (bound : ∀ k, v ≤ u x k) : v = 0 := by
  exact PercolationEndpoint.no_infinite_exits H x v hv bound

theorem cylinder_extinction {p : ℝ} {V I : Type*} {w : V → I → ℝ}
    {dest : V → I → V} {u : V → ℕ → ℝ}
    {C : Type*} [Fintype C] [Nonempty C]
    {color : V → C} {a : ℕ → V → I → ℝ} {f : ℕ → C → ℝ}
    (hc : Communicates color w dest)
    (hf : ∀ n c, 0 < f n c) (ha : ∀ n, Majorizes color (a n) dest (f n))
    (hw : ∀ x i, Tendsto (fun n ↦ a n x i) atTop (𝓝 (w x i)))
    (hp : p ∈ Set.Ico (0 : ℝ) 1) (hw' : ∀ x i, w x i ∈ Set.Icc (0 : ℝ) p)
    (hu : ∀ x k, u x k ∈ Set.Icc (0 : ℝ) 1) (H : Cylinders p w dest u)
    (x : V) (v : ℝ) (hv : 0 ≤ v) (bound : ∀ k, v ≤ u x k) :
    v = 0 := by
  exact PercolationEndpoint.cylinder_extinction hc hf ha hw hp hw' hu H x v hv bound

theorem recurrent_tail {C : Type*} [Finite C] (c : ℕ → C) :
    ∃ (S : Set C) (N : ℕ), S.Nonempty ∧ (∀ n ≥ N, c n ∈ S) ∧
      ∀ P : C → Prop, (∃ x ∈ S, P x) →
        (∀ n ≥ N, P (c (n+1)) → P (c n)) → ∀ x ∈ S, P x := by
  exact PercolationEndpoint.recurrent_tail c

end PercolationEndpointChallenge
