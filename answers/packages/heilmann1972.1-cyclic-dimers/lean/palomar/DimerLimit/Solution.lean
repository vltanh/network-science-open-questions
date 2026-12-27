module

public import DimerLimit.Cyclic
public import DimerLimit.LadderBalanced
public import DimerLimit.Gap
public import DimerLimit.GapWeighted
public import DimerLimit.GapOrbits

public section

open Finset Real Filter Topology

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
        Tendsto (fun n => entropy (G n) (y n) (j n)) atTop (𝓝 (endpoint P r)) := by
  exact DimerLimit.cyclic s t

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
    Tendsto (fun n => entropy (G n) (b n) (j n)) atTop (𝓝 (endpoint P r)) := by
  exact DimerLimit.all_sizes g d o f h pb t conv grow dens

theorem local_limit (g : ∀ n, Pairs (G n)) (d : ∀ n, Degree (G n) a)
    (o : ∀ n, OrbitClasses (G n) (c n)) (f : ∀ n, ConstantOn (G n) (c n) (b n))
    (h : ∀ n, Box (G n) (b n) B) (pb : 0 ≤ B) (t : ∀ n, Saturated (G n) (j n))
    (lc : LocalCauchy G b) :
    ∃ (P : ℝ → ℝ) (r : ℝ),
      (∀ μ, Tendsto (fun n => perSite (G n) (b n) μ) atTop (𝓝 (P μ))) ∧
      Tendsto (fun n => j n / sizeOfGraph (V n)) atTop (𝓝 r) ∧
      BddBelow (Set.range (fun μ => P μ - r*μ)) ∧
      Tendsto (fun n => entropy (G n) (b n) (j n)) atTop (𝓝 (endpoint P r)) ∧
      Tendsto (fun μ => P μ - r*μ) atTop (𝓝 (endpoint P r)) := by
  exact DimerLimit.local_limit g d o f h pb t lc

theorem thermodynamic_limit (g : ∀ n, Pairs (G n)) (d : ∀ n, Degree (G n) a)
    (o : ∀ n, OrbitClasses (G n) (c n)) (f : ∀ n, ConstantOn (G n) (c n) (b n))
    (h : ∀ n, Box (G n) (b n) B) (pb : 0 ≤ B) (t : ∀ n, Saturated (G n) (j n))
    (conv : ∀ μ, Tendsto (fun n => perSite (G n) (b n) μ) atTop (𝓝 (P μ))) :
    ∃ r : ℝ, Tendsto (fun n => j n / sizeOfGraph (V n)) atTop (𝓝 r) ∧
      BddBelow (Set.range (fun μ => P μ - r*μ)) ∧
      Tendsto (fun n => entropy (G n) (b n) (j n)) atTop (𝓝 (endpoint P r)) ∧
      Tendsto (fun μ => P μ - r*μ) atTop (𝓝 (endpoint P r)) := by
  exact DimerLimit.thermodynamic_limit g d o f h pb t conv

theorem attained_limit (g : ∀ n, Pairs (G n)) (d : ∀ n, Degree (G n) a)
    (o : ∀ n, OrbitClasses (G n) (c n)) (f : ∀ n, ConstantOn (G n) (c n) (b n))
    (h : ∀ n, Box (G n) (b n) B) (pb : 0 ≤ B) (t : ∀ n, Saturated (G n) (j n))
    (conv : ∀ μ, Tendsto (fun n => perSite (G n) (b n) μ) atTop (𝓝 (P μ)))
    {r : ℝ} (attained : ∀ n, j n / sizeOfGraph (V n) = r) :
    Tendsto (fun n => entropy (G n) (b n) (j n)) atTop (𝓝 (endpoint P r)) := by
  exact DimerLimit.attained_limit g d o f h pb t conv attained

theorem local_pressure (g : ∀ n, Pairs (G n)) (d : ∀ n, Degree (G n) a)
    (h : ∀ n, Box (G n) (b n) B) (lc : LocalCauchy G b) :
    ∃ P : ℝ → ℝ, ∀ μ, Tendsto (fun n => perSite (G n) (b n) μ) atTop (𝓝 (P μ)) := by
  exact DimerLimit.local_pressure g d h lc

end

theorem saturate (I : Type*) [Fintype I] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (V : Type*) [Fintype V] [DecidableEq V]
      (G : Edges V) (c : Finset V → I) (b : Finset V → ℝ)
      (a j k : ℕ) (B μ : ℝ), Pairs G → Degree G a → OrbitClasses G c →
      ConstantOn G c b → Box G b B → 0 ≤ B → Saturated G j →
      (B + limitPrice a k (Fintype.card I)) * K ≤ μ →
      0 ≤ loss G b j μ - canonical G b j ∧
        loss G b j μ - canonical G b j ≤ (#G : ℝ) * errorTerm a k (Fintype.card I) := by
  exact DimerLimit.saturate I

theorem move_profile (I : Type*) [Fintype I] [DecidableEq I] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (V : Type*) [Fintype V] [DecidableEq V]
      (G : Edges V) (c : Finset V → I), Pairs G → OrbitClasses G c →
      ∀ x z : Finset V → ℝ, ConstantOn G c x → majorized G c x → majorized G c z →
      ∃ w, ConstantOn G c w ∧ Edmonds G w ∧ majorized G c w ∧
        (∑ e ∈ G, w e) = (∑ e ∈ G, z e) ∧
        (∑ e ∈ G, |w e - x e|) ≤ K * |(∑ e ∈ G, x e) - ∑ e ∈ G, z e| := by
  exact DimerLimit.move_profile I

section

variable {V : Type*} [DecidableEq V] {I : Type*} {G : Edges V} {x b : Finset V → ℝ}
    {u z : V} {a i j : ℕ} {c : Finset V → I}

theorem joint_triangle (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e) (v : V) (ne : u ≠ z) :
    joint G b u z * vacancy G b v ≤ joint G b u v + joint G b v z := by
  exact DimerLimit.joint_triangle g hb v ne

theorem triangle_step (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e) (v : V) (ne : u ≠ z) :
    joint G b u z * vacancy G b v ≤
      joint G b u v * vacancy G b z + joint G b v z := by
  exact DimerLimit.triangle_step g hb v ne

theorem dyadic_activities (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e)
    (a : ℕ) (deg : ∀ v : V, (#(incident G v) : ℝ) + 1 ≤ (2:ℝ)^a)
    (mon : ∀ u, 1 ≤ (2:ℝ)^a * vacancy G b u)
    (odd : ∀ S : Finset V, 2 ≤ #S → #S % 2 = 1 →
      (2:ℝ)^a + 1 ≤ (2:ℝ)^a * ((#S : ℝ) -
        2 * (∑ e ∈ inside G S, marginal G b e)))
    {m : ℕ} {L : Finset ℝ} (size : #L ≤ m)
    (levels : ∀ x : ℝ, x ∈ L ↔ ∃ e ∈ G, b e = x) :
    ∀ e ∈ G, b e ≤ (2:ℝ)^((9*a + 8)*m : ℕ) := by
  exact DimerLimit.dyadic_activities g hb a deg mon odd size levels

theorem log_concavity (g : Pairs G) (b : Finset V → ℝ) (lt : i ≤ j) :
    total (sized G i) b * total (sized G (j+1)) b ≤
      total (sized G (i+1)) b * total (sized G j) b := by
  exact DimerLimit.log_concavity g b lt

theorem realize [Fintype I] (g : Pairs G) (o : OrbitClasses G c)
    (d : Degree G a) (dx : Deep G a x) (f : ConstantOn G c x) :
    ∃ y, Box G y (budget a (Fintype.card I)) ∧ ConstantOn G c y ∧
      ∀ e ∈ G, profile (ensemble G) y e = x e := by
  exact DimerLimit.realize g o d dx f

variable [Fintype I]

theorem boundary (g : Pairs G) (d : Degree G a) (o : OrbitClasses G c)
    (hx : Edmonds G x) (f : ConstantOn G c x) (k : ℕ) :
    ∃ y, Box G y (limitPrice a k (Fintype.card I)) ∧
      ∀ z, cost G x y ≤ cost G x z + (#G : ℝ) * errorTerm a k (Fintype.card I) := by
  exact DimerLimit.boundary g d o hx f k

variable [Fintype V]

theorem matching_rows (g : Pairs G) (hx : ∀ e ∈ G, 0 ≤ x e) (t : Tests G x) :
    (∀ v, (∑ e ∈ incident G v, x e) ≤ 1) ∧
    (∀ S : Finset V, #S % 2 = 1 → 2 * (∑ e ∈ inside G S, x e) ≤ (#S : ℝ) - 1) := by
  exact DimerLimit.matching_rows g hx t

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
        (1 - delta a h) * ((#S : ℝ) - 1) / 2) := by
  exact DimerLimit.Ladder.ladder h a ph big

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
        (1 - reserve h) * ((#S : ℝ) - 1) / 2) := by
  exact DimerLimit.Ladder.balanced_ladder h ph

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
    (∀ u, (∑ e ∈ incident G u, b e) ≤ 4*T^2*(n : ℝ)^2*(64*T^4*(n : ℝ)^3)^n) := by
  exact DimerLimit.Gap.pair_bound g hb hT mon odd big

end Gap

namespace Gap

theorem even_coeff {V : Type*} [DecidableEq V] {G : Edges V} {b : Finset V → ℝ}
    {S : Finset V} {z : V → ℝ} (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e)
    (hz : ∀ i ∈ S, 0 ≤ z i) (k : ℕ) :
    (∑ A ∈ S.powersetCard (2*k),
      prob G b (fun M => ∀ i ∈ A, free M i) * ∏ i ∈ A, z i) ≤
    (∑ A ∈ S.powersetCard 2,
      prob G b (fun M => ∀ i ∈ A, free M i) * ∏ i ∈ A, z i)^k := by
  exact DimerLimit.Gap.even_coeff g hb hz k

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
    ∀ u v, u ≠ v → 1 < 4*T^2*(n : ℝ)^2*(64*T^4*(n : ℝ)^3)^(3*(q+k)) * joint G b u v := by
  exact DimerLimit.Gap.orbit_bound g hb hT mon odd big c sym wide

end Gap

end DimerLimitChallenge
