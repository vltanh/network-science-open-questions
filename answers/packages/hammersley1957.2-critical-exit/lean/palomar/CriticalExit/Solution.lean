module

public import CriticalExit.All

public section

open Finset Filter CriticalExit
open scoped Classical

namespace CriticalExitChallenge

theorem column_cost {V I : Type*} {B T : Finset V}
    (g : I → Bond V) (s : Finset I) (p : ℝ) (x : V) (hT : T ⊆ B) :
    (∑ C ∈ B.powerset, closed g s p C T * prob p s (spans g C x)) =
      if x ∈ T then 1 else 0 := by
  exact CriticalExit.column_cost g s p x hT

theorem exit_formula {V I : Type*} {B Y : Finset V} {x : V}
    (g : I → Bond V) (s : Finset I) (p : ℝ) (hx : x ∈ B)
    (hd : Disjoint B Y) :
    exits g s p B Y x = ∑ C ∈ B.powerset,
      demand (closed g s p) B Y C * prob p s (spans g C x) := by
  exact CriticalExit.exit_formula g s p hx hd

theorem miss_formula {V I : Type*} {B Y : Finset V} {x : V}
    (g : I → Bond V) (s : Finset I) (p : ℝ) (hx : x ∈ B)
    (hd : Disjoint B Y) :
    miss g s p B Y x = ∑ C ∈ B.powerset, closed g s p C (B ∪ Y) * prob p s (spans g C x) := by
  exact CriticalExit.miss_formula g s p hx hd

theorem exact_cost {V I : Type*}
    (g : I → Bond V) (s : Finset I) (p : ℝ) (B : Finset V) (f : Finset V → ℝ) :
    ∃ a : Finset V → ℝ, (∀ C ⊆ B, price (closed g s p) B a C = f C) ∧
      ∀ x : V, bill B a x = ∑ C ∈ B.powerset, f C * prob p s (spans g C x) := by
  exact CriticalExit.exact_cost g s p B f

theorem majorant {V I : Type*} {B Y : Finset V} {x : V} {p t : ℝ}
    (g : I → Bond V) (s : Finset I) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ B) (hd : Disjoint B Y) :
    exits g s p B Y x ≤ t ↔ ∃ a : Finset V → ℝ, bill B a x ≤ t ∧
      ∀ C ⊆ B, demand (closed g s p) B Y C ≤ price (closed g s p) B a C := by
  exact CriticalExit.majorant g s hp hx hd

theorem minorant {V I : Type*} {B Y : Finset V} {x : V} {p t : ℝ}
    (g : I → Bond V) (s : Finset I) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ B) (hd : Disjoint B Y) :
    t < exits g s p B Y x ↔ ∃ a : Finset V → ℝ, t < bill B a x ∧
      ∀ C ⊆ B, price (closed g s p) B a C ≤ demand (closed g s p) B Y C := by
  exact CriticalExit.minorant g s hp hx hd

theorem confined {V I : Type*} {B Y : Finset V} {x : V} {p t : ℝ}
    (g : I → Bond V) (s : Finset I) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ B) (hd : Disjoint B Y) :
    t < miss g s p B Y x ↔ ∃ a : Finset V → ℝ, t < bill B a x ∧
      ∀ C ⊆ B, price (closed g s p) B a C ≤ closed g s p C (B ∪ Y) := by
  exact CriticalExit.confined g s hp hx hd

theorem cut_point {V I : Type*} (G : Medium V I) (x : V)
    : G.cutPoint x = G.critical x := by
  exact CriticalExit.Medium.cut_point G x

theorem criterion {V I : Type*} (G : Medium V I) (x : V)
    : liminf (G.response (G.critical x)) atTop = 1 ↔ G.passes (G.cutPoint x) := by
  exact CriticalExit.Medium.criterion G x

theorem layer_bound {V I : Type*} (G : Medium V I)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (x : V) (n : ℕ) :
    #(G.layer x n) * p^(n+1) ≤
      exits G.edge (G.incident (G.ball x n)) p (G.ball x n) (G.layer x n) x := by
  exact CriticalExit.Medium.layer_bound G hp x n

theorem area_cost {V I : Type*} (G : Medium V I) {x : V} {n M : ℕ}
    {S U C Y : Finset V} (cap : ∀ u, #(G.layer u n) ≤ M)
    (hx : x ∈ S) (hc : C ⊆ G.ball x n ∩ U) (hy : Y ⊆ G.layer x n) :
    #C + #(G.area n (U \ C) ((S \ C) ∪ Y)) ≤
      #(G.area n U S) + ((n+1) * M) * #Y := by
  exact CriticalExit.Medium.area_cost G cap hx hc hy

theorem refresh {I : Type*}
    (p : ℝ) (s : Finset I) (D : Finset I → Finset I)
    (stable : ∀ a ⊆ s, ∀ b ⊆ s, D (splice (D a) a b) = D a) (f : Finset I → ℝ) :
    avg p s f = avg p s (fun a => avg p s (fun b => f (splice (D a) a b))) := by
  exact CriticalExit.refresh p s D stable f

theorem last_visit {V I : Type*} (G : Medium V I) {a b s : Finset I}
    (ha : a ⊆ s) (hb : b ⊆ s) (x : V) (U : Finset V) (n : ℕ) (S : Finset V) :
    let C := G.swept n U x a
    let Y := G.fresh n U x a
    let o := splice (touches G.edge s C) a b
    reach G.edge o U S ⊆ C ∪ reach G.edge b (U \ C) ((S \ C) ∪ Y) := by
  exact CriticalExit.Medium.last_visit G ha hb x U n S

theorem moment {V I : Type*} (G : Medium V I) {p a w : ℝ} {n M : ℕ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (ha : 1 ≤ a) (hw : 1 ≤ w)
    (cap : ∀ u, #(G.layer u n) ≤ M)
    (localBound : ∀ s : Finset I, ∀ U : Finset V, ∀ x,
      avg p s (fun o => (w*a^((n+1)*M))^#(G.fresh n U x o)) ≤ w)
    (s : Finset I) (U S : Finset V) (hs : S ⊆ U) :
    avg p s (fun o => a ^ #(reach G.edge o U S)) ≤ a ^ #(G.area n U S) * w ^ #S := by
  exact CriticalExit.Medium.moment G hp ha hw cap localBound s U S hs

theorem span_witness {V I : Type*} (G : Medium V I) {x : V}
    (o : Finset I) {U : Finset V} (hx : x ∈ U) :
    ∃ t ⊆ o, #t + 1 ≤ #(core G.edge o U x) ∧
      core G.edge o U x ⊆ G.ball x (#(core G.edge o U x) - 1) ∧
      core G.edge o U x ⊆ core G.edge t U x := by
  exact CriticalExit.Medium.span_witness G o hx

theorem thin {I : Type*}
    (s : Finset I) (p q : ℝ) (f : Finset I → ℝ) :
    avg p s (fun a => avg q s (fun b => f (a ∩ b))) = avg (p*q) s f := by
  exact CriticalExit.thin s p q f

theorem compare {V I : Type*} (G : Medium V I) {p q a w : ℝ} {M n : ℕ} {x : V} {U : Finset V}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (ha : 1 ≤ a) (hw : 1 ≤ w)
    (cap : ∀ u, #(G.layer u n) ≤ M)
    (localBound : ∀ s : Finset I, ∀ U : Finset V, ∀ x,
      avg (p*q) s (fun o => (w*a^((n+1)*M))^#(G.fresh n U x o)) ≤ w)
    (s : Finset I) (hx : x ∈ U) :
    avg p s (fun o => (a*q)^#(core G.edge o U x)) ≤ a^#(G.ball x n) * w := by
  exact CriticalExit.Medium.compare G hp hq ha hw cap localBound s hx

theorem escape_bound {V I : Type*} (G : Medium V I) {p a : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (ha : 1 ≤ a) (x : V) (n : ℕ) :
    a^(n+1)*(1-G.stay x p n) ≤
      avg p (G.incident (G.ball x n)) (fun o => a^#(core G.edge o (G.ball x (n+1)) x)) := by
  exact CriticalExit.Medium.escape_bound G hp ha x n

theorem secant {b : ℝ} {M : ℕ}
    (hb : 1 ≤ b) (hM : 0 < M) {k : ℕ} (hk : k ≤ M) :
    b^k ≤ 1+((b^M-1)/M)*k := by
  exact CriticalExit.secant hb hM hk

theorem response_bound {V I : Type*} (G : Medium V I) {p a b f : ℝ} {n M : ℕ}
    (h0 : 0 < p) (h1 : p ≤ 1) (hf : G.response p n ≤ f)
    (cap : ∀ u, #(G.layer u n) ≤ M)
    {d : ℝ} (hd : 0 ≤ d) (line : ∀ k : ℕ, k ≤ M → b^k ≤ 1+d*k)
    (ha : 1 ≤ a) (hw : 1 ≤ 1+d*f) (budget : (1+d*f)*a^((n+1)*M) ≤ b)
    (r : ℝ) (hr : p ≤ r) (hr1 : r ≤ 1) (hra : r < a*p) (x : V) :
    r ≤ G.critical x := by
  exact CriticalExit.Medium.response_bound G h0 h1 hf cap hd line ha hw budget r hr hr1 hra x

theorem room {V I : Type*} (G : Medium V I) {p : ℝ} {n : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hf : G.response p n < 1) (x : V) :
    p < G.critical x := by
  exact CriticalExit.Medium.room G hp hp1 hf x

theorem at_threshold {V I : Type*} (G : Medium V I)
    (x : V) (hp : 0 < G.critical x)
    (infinite : ∀ n, (G.layer x n).Nonempty) (n : ℕ) :
    1 ≤ G.response (G.critical x) n := by
  exact CriticalExit.Medium.at_threshold G x hp infinite n

theorem zero_response {V I : Type*} (G : Medium V I)
    (x : V) (n : ℕ) : G.response 0 n = 0 := by
  exact CriticalExit.Medium.zero_response G x n

theorem exit_test {V I : Type*} (G : Medium V I)
    (x : V) (infinite : ∀ n, (G.layer x n).Nonempty) :
    liminf (G.response (G.critical x)) atTop = 1 ↔
      0 < G.cutPoint x ∧ ∀ t : ℝ, 1 < t → ∀ N : ℕ, ∃ n ≥ N, ∀ y, ∃ a,
        bill (G.ball y n) a y ≤ t ∧ ∀ C ⊆ G.ball y n,
        demand (G.K (G.cutPoint x) y n) (G.ball y n) (G.layer y n) C ≤
          price (G.K (G.cutPoint x) y n) (G.ball y n) a C := by
  exact CriticalExit.Medium.exit_test G x infinite

theorem layers_nonempty {V I : Type*} (G : Medium V I)
    (hf : ∀ U : Finset V, U.Nonempty →
    ∃ u ∈ U, ∃ v ∉ U, ∃ i, (G.edge i).allows u v) (x : V) (n : ℕ) :
    (G.layer x n).Nonempty := by
  exact CriticalExit.Medium.layers_nonempty G hf x n

theorem gate_sufficient {V I : Type*} (G : Medium V I) {n : ℕ}
    (x : V) (hp : 0 < G.critical x)
    (infinite : ∀ n, (G.layer x n).Nonempty) (one : ∀ v, #(G.layer v n) ≤ 1) :
    liminf (G.response (G.critical x)) atTop = 1 := by
  exact CriticalExit.Medium.gate_sufficient G x hp infinite one

theorem endpoint {V I : Type*} (G : Medium V I)
    (x : V) (hp : G.critical x = 1)
    (infinite : ∀ n, (G.layer x n).Nonempty) :
    liminf (G.response (G.critical x)) atTop = 1 ↔ ∃ n, ∀ v, #(G.layer v n) ≤ 1 := by
  exact CriticalExit.Medium.endpoint G x hp infinite

theorem last_exit_loss {V : Type*} (M : ℝ) (X : Finset V) {A B : Finset V} (hb : B ⊆ A) :
    M * #X - (if B.Nonempty then 1 else 0) =
      (M * #X - #A) + (#(A \ B) : ℝ) + ((#B : ℝ) - if B.Nonempty then 1 else 0) := by
  exact CriticalExit.last_exit_loss M X hb

theorem influence_gap {M f p q t a b : ℝ} (hm : 0 < M) (hp : 0 ≤ p)
    (loss : t + p * a ≤ M) (fromC : q * M ≤ a)
    (budget : M ≤ t * f) (hf : 0 ≤ f) (frac : b ≤ p*q) :
    1 ≤ (1-b)*f := by
  exact CriticalExit.influence_gap hm hp loss fromC budget hf frac

theorem degree_cap {V I : Type*} (G : Medium V I) {x : V} {n M : ℕ}
    (symm : ∀ (i : I) (u v : V), (G.edge i).allows u v →
    ∃ j, (G.edge j).allows v u) (infinite : ∀ k, (G.layer x k).Nonempty)
    (cap : ∀ u, #(G.layer u n) ≤ M) : #(G.layer x 0) ≤ 3*M := by
  exact CriticalExit.Medium.degree_cap G symm infinite cap

theorem uniform_decay {V : Type*}
    {A : V → ℕ → ℝ}
    (bound : ∀ v, A v 0 ≤ 1) (mono : ∀ v, Antitone (A v))
    (loss : ∀ t : ℝ, 0 < t → ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ, ∃ m ≥ n, ∀ v,
      t ≤ A v m → A v m + d ≤ A v n) :
    ∀ t : ℝ, 0 < t → ∃ n, ∀ v, A v n < t := by
  exact CriticalExit.uniform_decay bound mono loss

theorem continuation {A : Type*} (s : Finset A) {w P H : A → ℝ} {h : ℝ}
    (hp : 0 < h) (hH : ∀ y ∈ s, 0 < H y) (hP : ∀ y ∈ s, 0 ≤ P y)
    (hn : ∑ y ∈ s, P y = 1) (hw : ∀ y ∈ s, P y * h ≤ w y * H y) :
    1 + Real.log h - ∑ y ∈ s, P y * Real.log (H y) ≤ ∑ y ∈ s, w y := by
  exact CriticalExit.continuation s hp hH hP hn hw

theorem simple_tree {D S : ℕ → ℕ → ℝ} {H : ℕ → ℝ} {p M : ℝ}
    (hp : 0 ≤ p) (hd : ∀ i, D 0 i = 1)
    (bound : ∀ k, ∃ b, ∀ i, D k i ∈ Set.Icc (0 : ℝ) b ∧ S k i ∈ Set.Icc (0 : ℝ) b)
    (base : ∀ i, S 1 (i+1) = D 1 (i+1) + p)
    (step : ∀ k i, S (k+2) (i+1) + p^2 * D k (i+1) = D (k+2) (i+1) + p * S (k+1) i)
    (neg : ∀ i, H i ≤ 0) (h : ∀ k i, 1 + H i - H (i+k) ≤ D k i)
    (k : ℕ) (top : ∀ i, S (k+1) i ≤ M) : 1 + p ≤ M := by
  exact CriticalExit.simple_tree hp hd bound base step neg h k top

theorem truncate {A B : Type*} (s : Finset A) (t : Finset B) (f : A → B)
    (w : A → ℝ) (u : B → ℝ) {c : ℝ} (into : ∀ i ∈ s, f i ∈ t)
    (fibres : ∀ j ∈ t, c * (∑ i ∈ s with f i = j, w i) ≤ u j) :
    c * ∑ i ∈ s, w i ≤ ∑ j ∈ t, u j := by
  exact CriticalExit.truncate s t f w u into fibres

theorem bundle_tree {D S : ℕ → ℕ → ℝ} {H : ℕ → ℝ} {c b M : ℝ} {n L : ℕ}
    (hc : 0 ≤ c) (hcb : c*b ≤ 1) (neg : ∀ i, H i ≤ 0)
    (h : ∀ k i, 1 + H i - H (i+k) ≤ D k i)
    (shift : ∀ i, D n (i+L) + c * (D (n+L) i - b * D n (i+L)) ≤ S n (i+L))
    (top : ∀ i, S n i ≤ M) : 1 + c*(1-b) ≤ M := by
  exact CriticalExit.bundle_tree hc hcb neg h shift top

theorem separate {V W : Type*} (s : Finset V) (F : V → Finset W) :
    ∃ t ⊆ s, (∀ u ∈ t, ∀ v ∈ t, u ≠ v → Disjoint (F u) (F v)) ∧
      (∀ x ∈ s, x ∉ t → ∃ y ∈ t, ¬ Disjoint (F x) (F y)) := by
  exact CriticalExit.separate s F

theorem collision_count {V : Type*} {Y Z : Finset V} (dep : ∀ y ∈ Y, y ∉ Z →
    ∃ z ∈ Y, z ∈ Z) :
    (#(Y \ Z) : ℝ) + (if Y.Nonempty then 1 else 0) ≤ #Y := by
  exact CriticalExit.collision_count dep

theorem graded_gap {M U D a b k f : ℝ} (hm : 0 < M) (ha : 0 < a)
    (hb : 0 < b) (hk : 0 < k)
    (mass : 1 ≤ k * (U+D))
    (overlap : a * U * M ≤ (f-1)*M)
    (pattern : b * D * M ≤ (f-1)*M) :
    1 + a*b/(k*(a+b)) ≤ f := by
  exact CriticalExit.graded_gap hm ha hb hk mass overlap pattern

theorem rigidity {J : Type*} [Fintype J] {W : J → J → ℝ} {H : J → ℝ} {Z : ℕ → J → ℝ}
    (hw : ∀ i j, 0 ≤ W i j)
    (strong : ∀ i j, Relation.ReflTransGen (fun x y => 0 < W y x) i j)
    (pos : ∀ i, 0 < H i) (init : ∀ i, Z 0 i = H i)
    (rec : ∀ n i, Z (n+1) i = ∑ j, W i j * Z n j)
    (sub : ∀ i, H i ≤ ∑ j, W i j * H j)
    (bound : ∃ b : ℝ, ∀ n : ℕ, ∃ m ≥ n, ∀ i, Z m i ≤ b)
    (u : J) : H u = ∑ j, W u j * H j := by
  exact CriticalExit.rigidity hw strong pos init rec sub bound u

theorem phase_row {J : Type*} [Fintype J] {W : J → J → ℝ}
    {K : Type*} (color : J → K) (next : K → K) (h : K → ℝ)
    (e : ∀ i j, W i j ≠ 0 → color j = next (color i))
    (eqn : ∀ i, h (color i) = ∑ j, W i j * h (color j)) (i : J) :
    (∑ j, W i j) * h (next (color i)) = h (color i) := by
  exact CriticalExit.phase_row color next h e eqn i

theorem periodic_layers {J : Type*} [Fintype J] {W : J → J → ℝ} {Z : ℕ → J → ℝ}
    {K : Type*} (color : J → K) (next : K → K) (h : K → ℝ)
    (e : ∀ i j, W i j ≠ 0 → color j = next (color i))
    (eqn : ∀ i, h (color i) = ∑ j, W i j * h (color j))
    (init : ∀ i, Z 0 i = 1) (rec : ∀ n i, Z (n+1) i = ∑ j, W i j * Z n j)
    (n : ℕ) (i : J) : Z n i * h (next^[n] (color i)) = h (color i) := by
  exact CriticalExit.periodic_layers color next h e eqn init rec n i

end CriticalExitChallenge
