module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max

@[expose] public section

open Finset Real Filter Topology

namespace DimerLimit

section

variable {V : Type*}
variable [DecidableEq V]

abbrev Edges (V : Type*) := Finset (Finset V)

def Pairs (G : Edges V) : Prop := ∀ e ∈ G, #e = 2

def Matching (M : Edges V) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, ∀ u ∈ e, u ∈ f → e = f

def free (M : Edges V) (u : V) : Prop := ∀ e ∈ M, u ∉ e

def inside (M : Edges V) (S : Finset V) : Edges V :=
  M.filter fun e => e ⊆ S

noncomputable def ensemble (G : Edges V) : Finset (Edges V) := by
  classical
  exact G.powerset.filter Matching

noncomputable def mass (b : Finset V → ℝ) (M : Edges V) := ∏ e ∈ M, b e

noncomputable def part (G : Edges V) (b : Finset V → ℝ) :=
  ∑ M ∈ ensemble G, mass b M

noncomputable def event (G : Edges V) (P : Edges V → Prop) : Finset (Edges V) := by
  classical
  exact (ensemble G).filter P

noncomputable def prob (G : Edges V) (b : Finset V → ℝ) (P : Edges V → Prop) :=
  (∑ M ∈ event G P, mass b M) / part G b

noncomputable def vacancy (G : Edges V) (b : Finset V → ℝ) (u : V) :=
  prob G b fun M => free M u

noncomputable def joint (G : Edges V) (b : Finset V → ℝ) (u v : V) :=
  prob G b fun M => free M u ∧ free M v

noncomputable def marginal (G : Edges V) (b : Finset V → ℝ) (e : Finset V) :=
  prob G b fun M => e ∈ M

def incident (M : Edges V) (u : V) := M.filter fun e => u ∈ e

def Preserves (G : Edges V) (x : Finset V → ℝ) (π : V ↪ V) :=
  (∀ e ∈ G, e.map π ∈ G) ∧ ∀ e ∈ G, x (e.map π) = x e

def Invariant (G : Edges V) (x : Finset V → ℝ) (w : Finset V → ℕ) :=
  ∀ π, Preserves G x π → ∀ e ∈ G, w (e.map π) = w e

def Tests (G : Edges V) (x : Finset V → ℝ) :=
  ∀ w : Finset V → ℕ, (∀ e ∈ G, w e ≤ 2) → Invariant G x w →
    ∃ M ∈ ensemble G, (∑ e ∈ G, (w e : ℝ) * x e) ≤ ∑ e ∈ M, (w e : ℝ)

noncomputable def slack (G : Edges V) (x : Finset V → ℝ) (v : V) :=
  1 - ∑ e ∈ incident G v, x e

end

section

variable {I : Type*}

abbrev Price (I : Type*) := I → Fin 4

noncomputable def price (p : Price I) (i : I) := (↑(p i).val : ℝ) - 1

end

section

variable {V : Type*} [DecidableEq V] {I : Type*}

def OrbitClasses (G : Edges V) (c : Finset V → I) :=
  ∀ e ∈ G, ∀ f ∈ G, c e = c f →
    ∃ π : V ↪ V, (∀ d ∈ G, d.map π ∈ G) ∧ (∀ d ∈ G, c (d.map π) = c d) ∧ e.map π = f

def ConstantOn (G : Edges V) (c : Finset V → I) (x : Finset V → ℝ) :=
  ∀ e ∈ G, ∀ f ∈ G, c e = c f → x e = x f

def majorized (G : Edges V) (c : Finset V → I) (x : Finset V → ℝ) :=
  ∀ p : Price I, ∃ M ∈ ensemble G,
    (∑ e ∈ G, price p (c e) * x e) ≤ ∑ e ∈ M, price p (c e)

def Edmonds (G : Edges V) (x : Finset V → ℝ) : Prop :=
  (∀ e ∈ G, 0 ≤ x e) ∧ (∀ v, (∑ e ∈ incident G v, x e) ≤ 1) ∧
    ∀ S : Finset V, #S % 2 = 1 → (2 : ℕ) * (∑ e ∈ inside G S, x e) ≤ (#S : ℝ) - 1

end

section

variable {V : Type*}

noncomputable def activity (y : Finset V → ℝ) (e : Finset V) := exp (y e)

noncomputable def total (F : Finset (Edges V)) (y : Finset V → ℝ) :=
  ∑ M ∈ F, mass (activity y) M

noncomputable def pressure (G : Edges V) (y : Finset V → ℝ) :=
  log (total (ensemble G) y)

noncomputable def prodSum (G : Edges V) (x y : Finset V → ℝ) :=
  ∑ e ∈ G, x e * y e

noncomputable def cost (G : Edges V) (x y : Finset V → ℝ) :=
  pressure G y - prodSum G x y

noncomputable def law (F : Finset (Edges V)) (y : Finset V → ℝ) (M : Edges V) :=
  mass (activity y) M / total F y

noncomputable def profile (F : Finset (Edges V)) (y : Finset V → ℝ) (e : Finset V) : ℝ := by
  classical
  exact ∑ M ∈ F, if e ∈ M then law F y M else 0

def Box (G : Edges V) (y : Finset V → ℝ) (L : ℝ) := ∀ e ∈ G, |y e| ≤ L

noncomputable def budget (a m : ℕ) := (9*a+9:ℝ)*(m+1:ℝ)

variable [DecidableEq V]

def Degree (G : Edges V) (a : ℕ) :=
  ∀ v, (#(incident G v) : ℝ) + 1 ≤ (2:ℝ)^a

def Deep (G : Edges V) (a : ℕ) (x : Finset V → ℝ) :=
  (∀ e ∈ G, 1 ≤ (2:ℝ)^a * x e) ∧
  (∀ u, 1 ≤ (2:ℝ)^a * slack G x u) ∧
    ∀ S : Finset V, 2 ≤ #S → #S % 2 = 1 →
      (2:ℝ)^a + 1 ≤ (2:ℝ)^a * ((#S : ℝ) -
        2 * (∑ e ∈ inside G S, x e))

noncomputable def radius (k : ℕ) : ℝ := (((2 : ℕ) : ℝ)^k)⁻¹

noncomputable def limitPrice (a k m : ℕ) := budget (a+2+k) m

noncomputable def errorTerm (a k m : ℕ) := 10 * radius k * limitPrice a k m

noncomputable def tilt (b : Finset V → ℝ) (μ : ℝ) (e : Finset V) := b e + μ

noncomputable def grand (G : Edges V) (b : Finset V → ℝ) (μ : ℝ) :=
  pressure G (tilt b μ)

noncomputable def loss (G : Edges V) (b : Finset V → ℝ) (r μ : ℝ) :=
  grand G b μ - r*μ

noncomputable def sized (G : Edges V) (j : ℕ) := (ensemble G).filter fun M => #M = j

def Saturated (G : Edges V) (j : ℕ) :=
  (sized G j).Nonempty ∧ ∀ M ∈ ensemble G, #M ≤ j

noncomputable def canonical (G : Edges V) (b : Finset V → ℝ) (j : ℕ) :=
  log (total (sized G j) b)

noncomputable def endpoint (P : ℝ → ℝ) (r : ℝ) :=
  sInf (Set.range (fun μ : ℝ => P μ - r*μ))

def snip (G : Edges V) (v : V) : Edges V := G.filter fun e => v ∉ e

def links [Fintype V] (G : Edges V) (v : V) : Finset V :=
  univ.filter fun u => ({u,v} : Finset V) ∈ G

end

section

noncomputable def sizeOfGraph (V : Type*) [Fintype V] := (Fintype.card V : ℝ)

noncomputable def perSite {V : Type*} [Fintype V] (G : Edges V)
    (b : Finset V → ℝ) (μ : ℝ) := grand G b μ / sizeOfGraph V

noncomputable def entropy {V : Type*} [Fintype V] (G : Edges V)
    (b : Finset V → ℝ) (j : ℕ) := canonical G b j / sizeOfGraph V

end

section

variable {V W : Type*} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]

def Agree (b : Finset V → ℝ) (c : Finset W → ℝ) :
    ℕ → Edges V → V → Edges W → W → Prop
  | 0, _, _, _, _ => True
  | r+1, G, v, H, w =>
    ∃ f : V → W, Set.BijOn f ↑(links G v) ↑(links H w) ∧
      ∀ u ∈ links G v, b {u,v} = c {f u,w} ∧
        Agree b c r (snip G v) u (snip H w) (f u)

def Coupled (G : Edges V) (b : Finset V → ℝ) (H : Edges W) (c : Finset W → ℝ)
    (r : ℕ) (δ : ℝ) : Prop :=
  ∃ π : V → W → ℝ, (∀ v w, 0 ≤ π v w) ∧
    (∀ v, ∑ w, π v w ≤ 1 / sizeOfGraph V) ∧
    (∀ w, ∑ v, π v w ≤ 1 / sizeOfGraph W) ∧
    1 - δ ≤ ∑ v, ∑ w, π v w ∧ ∀ v w, 0 < π v w → Agree b c r G v H w

def LocalCauchy {U : ℕ → Type*} [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)]
    (G : ∀ n, Edges (U n)) (b : ∀ n, Finset (U n) → ℝ) : Prop :=
  ∀ r : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, Coupled (G m) (b m) (G n) (b n) r δ

end

section

variable {A Γ H : Type*} [DecidableEq A] [AddGroup Γ] [AddGroup H] [DecidableEq H]

def spanEdge (φ : Γ →+ H) (x : H) (p : A × A × Γ) : Finset (A × H) :=
  {(p.1,x),(p.2.1,x + φ p.2.2)}

def Periodic (D : Finset (A × A × Γ)) (b : A × A × Γ → ℝ) (φ : Γ →+ H)
    (G : Edges (A × H)) (y : Finset (A × H) → ℝ) : Prop :=
  Pairs G ∧ (∀ i x u, ({(i,x),u} : Finset (A × H)) ∈ G ↔
    ∃ p ∈ D, p.1 = i ∧ u = (p.2.1,x + φ p.2.2)) ∧
    ∀ p ∈ D, ∀ x, y (spanEdge φ x p) = b p

end

section

noncomputable def topSize {V : Type*} (G : Edges V) := (ensemble G).sup card

def Separating {Γ : Type*} [AddGroup Γ] {H : ℕ → Type*} [∀ n, AddGroup (H n)]
    (φ : ∀ n, Γ →+ H n) : Prop :=
  ∀ S : Finset Γ, ∀ᶠ n in atTop, Set.InjOn (φ n) ↑S

end

end DimerLimit

namespace DimerLimit.Ladder

def block (h : ℕ) := range (2 * h + 1)

def tip (h : ℕ) (s : Bool) := 2 * h - if s then 0 else 1

def rung (h : ℕ) : Finset ℕ := {tip (h+1) false, tip (h+1) true}

def rail (h : ℕ) (s : Bool) : Finset ℕ := {tip h s, tip (h+1) s}

def stage (h : ℕ) : Edges ℕ := {rung h, rail h false, rail h true}

def graph (h : ℕ) : Edges ℕ := (range h).biUnion stage

noncomputable def activity (a : ℝ) : ℕ → Finset ℕ → ℝ
  | 0, _ => 1
  | h+1, e => if e ⊆ block (h+1) then a * activity a h e else activity a h e

noncomputable def delta (a : ℝ) (h : ℕ) := 1 / ((2 : ℕ) * a * ((2 : ℕ) * h + 1 : ℝ))

noncomputable def balanced (h : ℕ) (e : Finset ℕ) :=
  if e ∈ (range h).image rung then activity (2 : ℕ) h e else (2 : ℕ) * activity (2 : ℕ) h e

noncomputable def reserve (h : ℕ) := 1 / ((24 : ℕ) * ((2 : ℕ) * h + 1 : ℝ))

end DimerLimit.Ladder

open DimerLimit

namespace DimerLimitChallenge

section

variable {A Γ : Type*} [DecidableEq A] [Fintype A] [Nonempty A] [AddGroup Γ]
    {D : Finset (A × A × Γ)} {b : A × A × Γ → ℝ}
    {H : ℕ → Type*} [∀ n, AddGroup (H n)] [∀ n, Fintype (H n)] [∀ n, DecidableEq (H n)]
    {φ : ∀ n, Γ →+ H n} {G : ∀ n, Edges (A × H n)} {y : ∀ n, Finset (A × H n) → ℝ}

theorem cyclic [Infinite Γ] (s : ∀ n, Periodic D b (φ n) (G n) (y n))
    (t : Separating φ) :
    ∃ (P : ℝ → ℝ) (ρ : ℝ),
      (∀ μ, Tendsto (fun n => perSite (G n) (y n) μ) atTop (𝓝 (P μ))) ∧
      Tendsto (fun n => topSize (G n) / sizeOfGraph (A × H n)) atTop (𝓝 ρ) ∧
      BddBelow (Set.range (fun μ => P μ - ρ*μ)) ∧
      Tendsto (fun n => entropy (G n) (y n) (topSize (G n))) atTop (𝓝 (endpoint P ρ)) ∧
      Tendsto (fun μ => P μ - ρ*μ) atTop (𝓝 (endpoint P ρ)) ∧
      ∀ (j : ℕ → ℕ) (r : ℝ), (∀ n, (sized (G n) (j n)).Nonempty) →
        Tendsto (fun n => j n / sizeOfGraph (A × H n)) atTop (𝓝 r) →
        BddBelow (Set.range (fun μ => P μ - r*μ)) ∧
        Tendsto (fun n => entropy (G n) (y n) (j n)) atTop (𝓝 (endpoint P r)) := by sorry

end

section

variable {I : Type*} [Fintype I] {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    {G : ∀ n, Edges (V n)} {c : ∀ n, Finset (V n) → I}
    {b : ∀ n, Finset (V n) → ℝ} {a : ℕ} {j : ℕ → ℕ} {B : ℝ}
    {P : ℝ → ℝ}

theorem all_sizes (g : ∀ n, Pairs (G n)) (d : ∀ n, Degree (G n) a)
    (o : ∀ n, OrbitClasses (G n) (c n)) (f : ∀ n, ConstantOn (G n) (c n) (b n))
    (h : ∀ n, Box (G n) (b n) B) (pb : 0 ≤ B) (t : ∀ n, (sized (G n) (j n)).Nonempty)
    (conv : ∀ μ, Tendsto (fun n => perSite (G n) (b n) μ) atTop (𝓝 (P μ)))
    (grow : Tendsto (fun n => sizeOfGraph (V n)) atTop atTop)
    {r : ℝ} (dens : Tendsto (fun n => j n / sizeOfGraph (V n)) atTop (𝓝 r)) :
    BddBelow (Set.range (fun μ => P μ - r*μ)) ∧
    Tendsto (fun n => entropy (G n) (b n) (j n)) atTop (𝓝 (endpoint P r)) := by sorry

theorem local_limit (g : ∀ n, Pairs (G n)) (d : ∀ n, Degree (G n) a)
    (o : ∀ n, OrbitClasses (G n) (c n)) (f : ∀ n, ConstantOn (G n) (c n) (b n))
    (h : ∀ n, Box (G n) (b n) B) (pb : 0 ≤ B) (t : ∀ n, Saturated (G n) (j n))
    (lc : LocalCauchy G b) :
    ∃ (P : ℝ → ℝ) (r : ℝ),
      (∀ μ, Tendsto (fun n => perSite (G n) (b n) μ) atTop (𝓝 (P μ))) ∧
      Tendsto (fun n => j n / sizeOfGraph (V n)) atTop (𝓝 r) ∧
      BddBelow (Set.range (fun μ => P μ - r*μ)) ∧
      Tendsto (fun n => entropy (G n) (b n) (j n)) atTop (𝓝 (endpoint P r)) ∧
      Tendsto (fun μ => P μ - r*μ) atTop (𝓝 (endpoint P r)) := by sorry

theorem thermodynamic_limit (g : ∀ n, Pairs (G n)) (d : ∀ n, Degree (G n) a)
    (o : ∀ n, OrbitClasses (G n) (c n)) (f : ∀ n, ConstantOn (G n) (c n) (b n))
    (h : ∀ n, Box (G n) (b n) B) (pb : 0 ≤ B) (t : ∀ n, Saturated (G n) (j n))
    (conv : ∀ μ, Tendsto (fun n => perSite (G n) (b n) μ) atTop (𝓝 (P μ))) :
    ∃ r : ℝ, Tendsto (fun n => j n / sizeOfGraph (V n)) atTop (𝓝 r) ∧
      BddBelow (Set.range (fun μ => P μ - r*μ)) ∧
      Tendsto (fun n => entropy (G n) (b n) (j n)) atTop (𝓝 (endpoint P r)) ∧
      Tendsto (fun μ => P μ - r*μ) atTop (𝓝 (endpoint P r)) := by sorry

theorem attained_limit (g : ∀ n, Pairs (G n)) (d : ∀ n, Degree (G n) a)
    (o : ∀ n, OrbitClasses (G n) (c n)) (f : ∀ n, ConstantOn (G n) (c n) (b n))
    (h : ∀ n, Box (G n) (b n) B) (pb : 0 ≤ B) (t : ∀ n, Saturated (G n) (j n))
    (conv : ∀ μ, Tendsto (fun n => perSite (G n) (b n) μ) atTop (𝓝 (P μ)))
    {r : ℝ} (attained : ∀ n, j n / sizeOfGraph (V n) = r) :
    Tendsto (fun n => entropy (G n) (b n) (j n)) atTop (𝓝 (endpoint P r)) := by sorry

theorem local_pressure (g : ∀ n, Pairs (G n)) (d : ∀ n, Degree (G n) a)
    (h : ∀ n, Box (G n) (b n) B) (lc : LocalCauchy G b) :
    ∃ P : ℝ → ℝ, ∀ μ, Tendsto (fun n => perSite (G n) (b n) μ) atTop (𝓝 (P μ)) := by sorry

end

theorem saturate (I : Type*) [Fintype I] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (V : Type*) [Fintype V] [DecidableEq V]
      (G : Edges V) (c : Finset V → I) (b : Finset V → ℝ)
      (a j k : ℕ) (B μ : ℝ), Pairs G → Degree G a → OrbitClasses G c →
      ConstantOn G c b → Box G b B → 0 ≤ B → Saturated G j →
      (B + limitPrice a k (Fintype.card I)) * K ≤ μ →
      0 ≤ loss G b j μ - canonical G b j ∧
        loss G b j μ - canonical G b j ≤ (#G : ℝ) * errorTerm a k (Fintype.card I) := by sorry

theorem move_profile (I : Type*) [Fintype I] [DecidableEq I] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (V : Type*) [Fintype V] [DecidableEq V]
      (G : Edges V) (c : Finset V → I), Pairs G → OrbitClasses G c →
      ∀ x z : Finset V → ℝ, ConstantOn G c x → majorized G c x → majorized G c z →
      ∃ w, ConstantOn G c w ∧ Edmonds G w ∧ majorized G c w ∧
        (∑ e ∈ G, w e) = (∑ e ∈ G, z e) ∧
        (∑ e ∈ G, |w e - x e|) ≤ K * |(∑ e ∈ G, x e) - ∑ e ∈ G, z e| := by sorry

section

variable {V : Type*} [DecidableEq V] {I : Type*} {G : Edges V} {x b : Finset V → ℝ}
    {u z : V} {a i j : ℕ} {c : Finset V → I}

theorem joint_triangle (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e) (v : V) (ne : u ≠ z) :
    joint G b u z * vacancy G b v ≤ joint G b u v + joint G b v z := by sorry

theorem triangle_step (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e) (v : V) (ne : u ≠ z) :
    joint G b u z * vacancy G b v ≤
      joint G b u v * vacancy G b z + joint G b v z := by sorry

theorem dyadic_activities (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e)
    (a : ℕ) (deg : ∀ v : V, (#(incident G v) : ℝ) + 1 ≤ (2:ℝ)^a)
    (mon : ∀ u, 1 ≤ (2:ℝ)^a * vacancy G b u)
    (odd : ∀ S : Finset V, 2 ≤ #S → #S % 2 = 1 →
      (2:ℝ)^a + 1 ≤ (2:ℝ)^a * ((#S : ℝ) -
        2 * (∑ e ∈ inside G S, marginal G b e)))
    {m : ℕ} {L : Finset ℝ} (size : #L ≤ m)
    (levels : ∀ x : ℝ, x ∈ L ↔ ∃ e ∈ G, b e = x) :
    ∀ e ∈ G, b e ≤ (2:ℝ)^((9*a + 8)*m : ℕ) := by sorry

theorem log_concavity (g : Pairs G) (b : Finset V → ℝ) (lt : i ≤ j) :
    total (sized G i) b * total (sized G (j+1)) b ≤
      total (sized G (i+1)) b * total (sized G j) b := by sorry

theorem realize [Fintype I] (g : Pairs G) (o : OrbitClasses G c)
    (d : Degree G a) (dx : Deep G a x) (f : ConstantOn G c x) :
    ∃ y, Box G y (budget a (Fintype.card I)) ∧ ConstantOn G c y ∧
      ∀ e ∈ G, profile (ensemble G) y e = x e := by sorry

variable [Fintype I]

theorem boundary (g : Pairs G) (d : Degree G a) (o : OrbitClasses G c)
    (hx : Edmonds G x) (f : ConstantOn G c x) (k : ℕ) :
    ∃ y, Box G y (limitPrice a k (Fintype.card I)) ∧
      ∀ z, cost G x y ≤ cost G x z + (#G : ℝ) * errorTerm a k (Fintype.card I) := by sorry

variable [Fintype V]

theorem matching_rows (g : Pairs G) (hx : ∀ e ∈ G, 0 ≤ x e) (t : Tests G x) :
    (∀ v, (∑ e ∈ incident G v, x e) ≤ 1) ∧
    (∀ S : Finset V, #S % 2 = 1 → 2 * (∑ e ∈ inside G S, x e) ≤ (#S : ℝ) - 1) := by sorry

end

namespace Ladder
open DimerLimit.Ladder

theorem ladder (h : ℕ) (a : ℝ) (ph : 0 < h) (big : 16 * (h : ℝ) ≤ a) :
    Pairs (graph h) ∧
    (∀ e ∈ graph h, e ⊆ block h ∧ 0 < DimerLimit.Ladder.activity a h e) ∧
    (∀ v, #((graph h).filter fun e => v ∈ e) ≤ 3) ∧
    ({0,1} : Finset ℕ) ∈ graph h ∧ DimerLimit.Ladder.activity a h {0,1} = a ^ h ∧
    0 < delta a h ∧ delta a h < 1 ∧
    (∀ v ∈ block h, delta a h ≤ vacancy (graph h) (DimerLimit.Ladder.activity a h) v) ∧
    (∀ S ⊆ block h, #S % 2 = 1 →
      (∑ e ∈ inside (graph h) S, marginal (graph h) (DimerLimit.Ladder.activity a h) e) ≤
        (1 - delta a h) * ((#S : ℝ) - 1) / 2) := by sorry

theorem balanced_ladder (h : ℕ) (ph : 0 < h) :
    Pairs (graph h) ∧
    (∀ e ∈ graph h, e ⊆ block h ∧ 0 < balanced h e) ∧
    (∀ v, #((graph h).filter fun e => v ∈ e) ≤ 3) ∧
    ({0,1} : Finset ℕ) ∈ graph h ∧ balanced h {0,1} = 2 ^ (h+1) ∧
    0 < reserve h ∧ reserve h < 1 ∧
    (∀ e ∈ graph h, reserve h ≤ marginal (graph h) (balanced h) e) ∧
    (∀ v ∈ block h, reserve h ≤ vacancy (graph h) (balanced h) v) ∧
    (∀ S ⊆ block h, #S % 2 = 1 →
      (∑ e ∈ inside (graph h) S, marginal (graph h) (balanced h) e) ≤
        (1 - reserve h) * ((#S : ℝ) - 1) / 2) := by sorry

end Ladder

namespace Gap

theorem pair_bound {V : Type*} [DecidableEq V] {G : Edges V} {b : Finset V → ℝ} {T : ℝ}
    {n : ℕ} (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e) (hT : 1 ≤ T)
    (mon : ∀ v, 1 ≤ T * vacancy G b v)
    (odd : ∀ S : Finset V, 3 ≤ #S → #S % 2 = 1 →
      T + 1 ≤ T * ((#S : ℝ) - 2 * (∑ e ∈ inside G S, marginal G b e)))
    (big : 2*T ≤ (n : ℝ)) :
    (∀ u v, u ≠ v →
      1 < 4*T^2*(n : ℝ)^2*(64*T^4*(n : ℝ)^3)^n * joint G b u v) ∧
    (∀ u, (∑ e ∈ incident G u, b e) ≤ 4*T^2*(n : ℝ)^2*(64*T^4*(n : ℝ)^3)^n) := by sorry

end Gap

namespace Gap

theorem even_coeff {V : Type*} [DecidableEq V] {G : Edges V} {b : Finset V → ℝ}
    {S : Finset V} {z : V → ℝ} (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e)
    (hz : ∀ i ∈ S, 0 ≤ z i) (k : ℕ) :
    (∑ A ∈ S.powersetCard (2*k),
      prob G b (fun M => ∀ i ∈ A, free M i) * ∏ i ∈ A, z i) ≤
    (∑ A ∈ S.powersetCard 2,
      prob G b (fun M => ∀ i ∈ A, free M i) * ∏ i ∈ A, z i)^k := by sorry

end Gap

namespace Gap

theorem orbit_bound {V : Type*} [DecidableEq V] [Fintype V]
    {G : Edges V} {b : Finset V → ℝ} {T : ℝ} {n q k : ℕ}
    (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e) (hT : 1 ≤ T)
    (mon : ∀ v, 1 ≤ T * vacancy G b v)
    (odd : ∀ S : Finset V, 3 ≤ #S → #S % 2 = 1 →
      T + 1 ≤ T * ((#S : ℝ) - 2 * (∑ e ∈ inside G S, marginal G b e)))
    (big : 2*T ≤ (n : ℝ)) (c : V → Fin q)
    (sym : ∀ u v, c u = c v → ∃ π : V ↪ V, π u = v ∧ (∀ e ∈ G, e.map π ∈ G) ∧
      ∀ e ∈ G, b (e.map π) = b e)
    (wide : n ≤ 2^k) :
    ∀ u v, u ≠ v → 1 < 4*T^2*(n : ℝ)^2*(64*T^4*(n : ℝ)^3)^(3*(q+k)) * joint G b u v := by sorry

end Gap

end DimerLimitChallenge
