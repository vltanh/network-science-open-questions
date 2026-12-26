module

public import Permeability.All

public section

open Finset Relation Permeability

namespace PermeabilityChallenge

theorem metric {V : Type*} {x : V} {root : V → V} {r : V → ℕ} {R H : V → V → Prop}
    (h : Fringe x root r R H) (d : MetricFrom R x r) :
    MetricFrom (addRoutes R H) x r := by
  exact Permeability.metric h d

theorem metric_minimal {V : Type*} {x : V} {r : V → ℕ} {R : V → V → Prop}
    (d : MetricFrom R x r) {k : ℕ} {y : V}
    (w : Reaches R x k y) : r y ≤ k := by
  exact Permeability.metric_minimal d w

theorem confinement {V : Type*} {x : V} {root : V → V} {r : V → ℕ} {R H : V → V → Prop}
    (h : Fringe x root r R H) {y : V}
    (p : ReflTransGen (addRoutes R H) x y) :
    ReflTransGen R x y ∨
      (ReflTransGen R x (root y) ∧
        ∃ t, ReflTransGen R x t ∧ root t = root y ∧
          ∀ z, root z = root y → r z ≤ r t) := by
  exact Permeability.confinement h p

theorem same_hits {V : Type*} {x : V} {root : V → V} {r : V → ℕ} {R H : V → V → Prop}
    (h : Fringe x root r R H) (o : r x = 0)
    (b : ∀ u v, R u v → r v ≤ r u + 1) (n : ℕ) :
    Hits (addRoutes R H) x r n ↔ Hits R x r n := by
  exact Permeability.same_hits h o b n

theorem same_finiteness {V : Type*} {x : V} {root : V → V} {r : V → ℕ} {R H : V → V → Prop}
    (h : Fringe x root r R H)
    (fin : ∀ u, {v | root v = root u}.Finite) :
    (Wet (addRoutes R H) x).Finite ↔ (Wet R x).Finite := by
  exact Permeability.same_finiteness h fin

theorem short_cell (n : ℕ) (hn : n < 5) :
    cellCount false n = cellCount true n := by
  exact Permeability.short_cell n hn

theorem gap_cell : cellCount false 5 = 16 ∧ cellCount true 5 = 12 := by
  exact Permeability.gap_cell

theorem terminal_time {L i j a : ℕ} (r : ℕ → ℕ) (o : r 0 = 0)
    (step : ∀ n, r (n+1) ≤ r n + 1) (back : ∀ n, r n ≤ r (n+1) + 1)
    (cycle : i + 2*a+1 ≤ j) (rep : r i = r j) (t : ℕ) (ht : t < j)
    (hit : L ≤ r t) (hor : L ≤ r (t+1)) :
    L+a+1 ≤ j ∧ (j = L+a+1 → i+a = L) := by
  exact Permeability.terminal_time r o step back cycle rep t ht hit hor

theorem shell_window (s t : Pattern) (k : ℕ) :
    (∀ j ≤ k, shell s j = shell t j) ↔ Agrees s t k := by
  exact Permeability.shell_window s t k

theorem decode {B F : ℕ → ℤ}
    (nz : F 0 ≠ 0) (s t : Pattern) (k : ℕ) :
    (∀ j ≤ k, response B F s (2*j) = response B F t (2*j)) ↔ Agrees s t k := by
  exact Permeability.decode nz s t k

theorem full_window {B F : ℕ → ℤ}
    (nz : F 0 ≠ 0) (s t : Pattern) (n : ℕ) :
    (∀ j ≤ n, response B F s j = response B F t j) ↔ Agrees s t (n/2) := by
  exact Permeability.full_window nz s t n

theorem periodic_decode {B F : ℕ → ℤ}
    (nz : F 0 ≠ 0) (s t : Pattern) (P : ℕ) (hp : 0 < P)
    (hs : ∀ i, s i = s (i % (P : ℤ))) (ht : ∀ i, t i = t (i % (P : ℤ)))
    (e : ∀ j ≤ P / 2, response B F s (2*j) = response B F t (2*j)) :
    s = t := by
  exact Permeability.periodic_decode nz s t P hp hs ht e

theorem near_hits {V : Type*} {x : V} {r : V → ℕ} {R S : V → V → Prop}
    {M : ℕ}
    (o : r x = 0) (b : ∀ u v, R u v → r v ≤ r u + 1)
    (layer : ∀ u v, S u v → r u = M) (n : ℕ) (hn : n ≤ M) :
    Hits (addRoutes R S) x r n ↔ Hits R x r n := by
  exact Permeability.near_hits o b layer n hn

theorem far_hits {V : Type*} {x : V} {r : V → ℕ} {R S T : V → V → Prop}
    {I K : V → Prop} {M : ℕ}
    (hx : ¬ I x)
    (ext : ∀ u v, R u v → (I u → K u) ∧ (I v → K v))
    (locS : ∀ u v, S u v → I u ∧ I v) (locT : ∀ u v, T u v → I u ∧ I v)
    (transfer : ∀ u v, K u → K v → (ReflTransGen S u v ↔ ReflTransGen T u v))
    (inside : ∀ u, I u → r u ≤ M) (n : ℕ) (hn : M < n) :
    Hits (addRoutes R S) x r n ↔ Hits (addRoutes R T) x r n := by
  exact Permeability.far_hits hx ext locS locT transfer inside n hn

theorem reverse_ports {V : Type*} {S T : V → V → Prop}
    (f : V ≃ V) (a b : V) (fa : f a = b) (fb : f b = a)
    (symm : ∀ u v, S u v → S v u) (iso : ∀ u v, S u v ↔ T (f u) (f v))
    (u v : V) (hu : u = a ∨ u = b) (hv : v = a ∨ v = b) :
    ReflTransGen S u v ↔ ReflTransGen T u v := by
  exact Permeability.reverse_ports f a b fa fb symm iso u v hu hv

theorem touch_time {L i j g : ℕ} (r : ℕ → ℕ) (o : r 0 = 0)
    (step : ∀ n, r (n+1) ≤ r n + 1) (back : ∀ n, r n ≤ r (n+1) + 1)
    (cycle : i + g ≤ j) (rep : r i = r j) (t : ℕ) (ht : t ≤ j) (hit : L ≤ r t) :
    2*L+g ≤ 2*j := by
  exact Permeability.touch_time r o step back cycle rep t ht hit

theorem panel_switch (g : Bool) :
    Function.Bijective (rotate g) ∧ Function.Bijective (reorder g) ∧
    (∀ i, pairImage (collapse g ∘ rotate g) (panel false i) =
      pairImage (collapse g) (panel true (reorder g i))) := by
  exact Permeability.panel_switch g

theorem packing_gap :
    panelCode true = panelCode false + (8*radix^64 + 16*radix^65 +
      10*radix^73 + 40*radix^74 + 48*radix^75) := by
  exact Permeability.packing_gap

theorem dry_product {E : Type*} [DecidableEq E]
    (q : ℝ) (A B : Finset E) :
    dry q A * dry q B = dry q (A ∪ B) * q ^ (A ∩ B).card := by
  exact Permeability.dry_product q A B

theorem identify {E : Type*} [DecidableEq E] {q : ℝ}
    {E' : Type*} [DecidableEq E'] (h0 : 0 < q) (h1 : q < 1)
    (A B : Finset E) (C D : Finset E')
    (a : dry q A = dry q C) (b : dry q B = dry q D)
    (c : dry q (A ∪ B) = dry q (C ∪ D)) :
    (A ∩ B).card = (C ∩ D).card := by
  exact Permeability.identify h0 h1 A B C D a b c

theorem joint_lower {q : ℝ}
    {D m : ℕ} (hD : 0 < D) (hm : m ≤ 2*D)
    (hq : q = 1 - 1/(2*(D : ℝ))) :
    1/4 ≤ q^m := by
  exact Permeability.joint_lower hD hm hq

theorem covariance {E : Type*} [DecidableEq E] {q : ℝ}
    {D : ℕ} (hD : 0 < D) (hq : q = 1 - 1/(2*(D : ℝ)))
    (A B : Finset E) (ha : A.card ≤ D) (hb : B.card ≤ D)
    (simple : (A ∩ B).card ≤ 1) :
    ((A ∩ B).card = 0 ∧ dry q (A ∪ B) - dry q A * dry q B = 0) ∨
    ((A ∩ B).card = 1 ∧ 1/(8*(D : ℝ)) ≤ dry q (A ∪ B) - dry q A * dry q B) := by
  exact Permeability.covariance hD hq A B ha hb simple

theorem threshold {a b c a' b' c' e : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b') (hb1 : b' ≤ 1)
    (he : 0 < e) (ea : |a'-a| ≤ e) (eb : |b'-b| ≤ e) (ec : |c'-c| ≤ e) :
    (c - a*b = 0 → c'-a'*b' < 4*e) ∧ (8*e ≤ c-a*b → 4*e < c'-a'*b') := by
  exact Permeability.threshold ha ha1 hb hb1 he ea eb ec

theorem adaptive_bound {X Ω : Type*} [Fintype Ω]
    (k : X → Ω → ℝ) (nextState : X → Ω → X) (f : X → Ω → ℝ)
    {u : ℝ} (hu : 0 ≤ u) (hk : ∀ x y, 0 ≤ k x y) (hf : ∀ x y, 0 ≤ f x y)
    (h : ∀ x, ∑ y, k x y * f x y ≤ u) (t : ℕ) (x : X) :
    moment k nextState f t x ≤ u^t := by
  exact Permeability.adaptive_bound k nextState f hu hk hf h t x

theorem adaptive_mean {X Ω : Type*} [Fintype Ω]
    (k : X → Ω → ℝ) (nextState : X → Ω → X) (f : X → Ω → ℝ)
    (h : ∀ x, ∑ y, k x y * f x y = 1) (t : ℕ) (x : X) :
    moment k nextState f t x = 1 := by
  exact Permeability.adaptive_mean k nextState f h t x

theorem concentration {Ω I : Type*} [Fintype Ω] [Fintype I]
    (P : Ω → ℝ) (W : I → Ω → ℝ)
    {B U V : ℝ} (b : B = Fintype.card I)
    (p : ∑ y, P y = 1) (e : ∀ i, ∑ y, P y * W i y = 1)
    (u : 0 ≤ U)
    (d : ∀ i, ∑ y, P y * (W i y * W i y) ≤ V)
    (o : ∀ i j, i ≠ j → ∑ y, P y * (W i y * W j y) ≤ U) :
    ∑ y, P y * (total W y - B)^2 ≤ B*V + B^2*(U-1) := by
  exact Permeability.concentration P W b p e u d o

theorem decision {Ω I H : Type*} [Fintype Ω] [Fintype I] [Fintype H]
    (P : H → Ω → ℝ) (W : H → I → Ω → ℝ) (dec : Ω → H)
    (alt : H → I → H) (inj : ∀ h, Function.Injective (alt h))
    {a B E : ℝ} (ha : 0 < a) (hb : 0 < B)
    (hp : ∀ h y, 0 ≤ P h y) (p : ∀ h, ∑ y, P h y = 1)
    (cost : ∀ h, ∑ y, P h y * (total (W h) y - B)^2 ≤ E)
    (change : ∀ h i y, a * P h y * W h i y ≤ P (alt h i) y) :
    a*B^2 * (∑ y, P (dec y) y) ≤
      (Fintype.card H : ℝ) * (4*a*E + 2*B) := by
  exact Permeability.decision P W dec alt inj ha hb hp p cost change

end PermeabilityChallenge
