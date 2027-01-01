module

public import CliqueSubdivisions.Surplus
public import CliqueSubdivisions.Threshold
public import CliqueSubdivisions.Family
public import CliqueSubdivisions.Slice
public import CliqueSubdivisions.Histogram
public import CliqueSubdivisions.Marginal
public import CliqueSubdivisions.Simplicity
public import CliqueSubdivisions.Arms
public import CliqueSubdivisions.Forest
public import CliqueSubdivisions.Pivot

public section

open SimpleGraph CliqueSubdivisions

namespace CliqueSubdivisionsChallenge

open CliqueSubdivisions Finset Filter Topology
open scoped BigOperators Classical

variable {n k : ℕ}

theorem core_replacement (G F : SimpleGraph (Fin n)) (hf : Thick F (core G))
    (he : ∀ x ∉ core G, ∀ y, F.Adj x y → G.Adj x y) : core F = core G := by
  exact CliqueSubdivisions.core_replacement G F hf he

theorem uniform_core (H F : SimpleGraph (Fin n)) (S : Finset (Fin n)) (m : ℕ)
    (hh : Thick H S) (hf : Thick F S) (he : twice H S = twice F S) :
    (coreGraphs H S m).card = (coreGraphs F S m).card := by
  exact CliqueSubdivisions.uniform_core H F S m hh hf he

theorem necessary (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n)) (L : ℕ)
    (hH : ∀ i, 2 ≤ deg H i) (hp : Contains H G L) (d : ℕ) :
    demand H d ≤ supply G d := by
  exact CliqueSubdivisions.necessary H G L hH hp d

theorem degree_test (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n)) (L : ℕ)
    (hH : ∀ i, 2 ≤ deg H i) (ha : Antitone (deg H)) (R : Router G k L) :
    Contains H G L ↔ ∀ d, demand H d ≤ supply G d := by
  exact CliqueSubdivisions.degree_test H G L hH ha R

theorem clique_test (G : SimpleGraph (Fin n)) (k L : ℕ) (hk : 3 ≤ k) (R : Router G k L) :
    Contains (⊤ : SimpleGraph (Fin k)) G L ↔ k ≤ supply G (k-1) := by
  exact CliqueSubdivisions.clique_test G k L hk R

theorem first_target (G : ℕ → SimpleGraph (Fin n)) (H : SimpleGraph (Fin k)) (L m D : ℕ)
    (hH : ∀ i, 2 ≤ deg H i) (ha : Antitone (deg H))
    (R : Router (G m) k L) (hd : ∀ i, deg H i ≤ D)
    (hl : ∀ d < D, demand H d ≤ supply (G m) d)
    (hf : First (fun i => demand H D ≤ supply (G i) D) m) :
    First (fun i => ∃ l, Contains H (G i) l) m := by
  exact CliqueSubdivisions.first_target G H L m D hH ha R hd hl hf

theorem first_clique (G : ℕ → SimpleGraph (Fin n)) (k L m : ℕ) (hk : 3 ≤ k)
    (R : Router (G m) k L) (hf : First (fun i => k ≤ supply (G i) (k-1)) m) :
    First (fun i => ∃ l, Contains (⊤ : SimpleGraph (Fin k)) (G i) l) m := by
  exact CliqueSubdivisions.first_clique G k L m hk R hf

theorem weight_ratio (s R v : ℕ) :
    ((s : ℝ) - v) * weight s R v ≤ 3 * ((v : ℝ)+1) * weight s R (v+1) := by
  exact CliqueSubdivisions.weight_ratio s R v

theorem weight_iteration (s R u j : ℕ) (hu : u < s) (hj : j ≤ u) :
    weight s R (u-j) ≤ (3 * (u : ℝ) / (s-u : ℝ)) ^ j * weight s R u := by
  exact CliqueSubdivisions.weight_iteration s R u j hu hj

theorem restriction_bound (s R u d : ℕ) (hu : u < s) (S : Finset (Fin s)) :
    restrictedWeight s R u d S ≤
      (∑ j : Fin (R+2), if d ≤ j.val then
        coeff j.val * (3 * (u : ℝ) / (s-u : ℝ))^j.val else 0)^S.card *
        weight s R u := by
  exact CliqueSubdivisions.restriction_bound s R u d hu S

theorem weighted_moment (s R u d a : ℕ) (hu : u < s) :
    moment (fun x : Fin s → Fin (R+2) => ∏ i, coeff (x i).val)
      (fun x => (∑ i, (x i).val) = u)
      (fun x => (univ.filter fun i => d ≤ (x i).val).card) a ≤
    (s.choose a : ℝ) * ((∑ j : Fin (R+2), if d ≤ j.val then
      coeff j.val * (3 * (u : ℝ) / (s-u : ℝ))^j.val else 0)^a *
      weight s R u) := by
  exact CliqueSubdivisions.weighted_moment s R u d a hu

theorem moment_error {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (B : Ω → Prop) (X : Ω → ℕ)
    (hw : ∀ x, 0 ≤ w x) (j r : ℕ) :
    |inversion j r (moment w B X) - prob w (fun x => B x ∧ X x = j)| ≤
      ((j+r).choose j : ℝ) * moment w B X (j+r) := by
  exact CliqueSubdivisions.moment_error w B X hw j r

theorem restricted_tail {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    (w : ∀ n, Ω n → ℝ) (B : ∀ n, Ω n → Prop)
    (X : ∀ n, Ω n → ℕ) (rate : ℝ) (hw : ∀ n x, 0 ≤ w n x)
    (hm : ∀ i, Tendsto (fun n => moment (w n) (B n) (X n) i)
      atTop (𝓝 (rate^i / i.factorial))) (k : ℕ) :
    Tendsto (fun n => prob (w n) (fun x => B n x ∧ k ≤ X n x))
      atTop (𝓝 (tail rate k)) := by
  exact CliqueSubdivisions.restricted_tail w B X rate hw hm k

theorem clique_limit {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    (w : ∀ n, Ω n → ℝ) (B : ∀ n, Ω n → Prop)
    (G : ∀ n, Ω n → SimpleGraph (Fin n)) (L : ℕ → ℕ) (k : ℕ) (rate : ℝ)
    (hk : 3 ≤ k) (hw : ∀ n x, 0 ≤ w n x) (h1 : ∀ n, ∑ x, w n x = 1)
    (hm : ∀ i, Tendsto (fun n => moment (w n) (B n)
      (fun x => supply (G n x) (k-1)) i) atTop (𝓝 (rate^i / i.factorial)))
    (hr : Tendsto (fun n => prob (w n)
      (fun x => Nonempty (Router (G n x) k (L n)))) atTop (𝓝 1)) :
    Tendsto (fun n => prob (w n)
      (fun x => ∃ l, Contains (⊤ : SimpleGraph (Fin k)) (G n x) l))
      atTop (𝓝 (tail rate k)) := by
  exact CliqueSubdivisions.clique_limit w B G L k rate hk hw h1 hm hr

theorem reverse_sum (P : Finset (Fin n) → Prop) (hP : Monotone P)
    (m : Fin n) (w : Finset (Fin n) → ℝ) :
    ((m.val : ℝ)+1) * (∑ π : Equiv.Perm (Fin n), if atStep P π m then w (through π m)
      else 0) = ∑ π : Equiv.Perm (Fin n),
        (pivots P (through π m)).card * w (through π m) := by
  exact CliqueSubdivisions.reverse_sum P hP m w

theorem reverse_bound (P : Finset (Fin n) → Prop) (hP : Monotone P)
    (m : Fin n) (good bad : Finset (Fin n) → Prop) :
    (((m.val : ℝ)+1) * (∑ π : Equiv.Perm (Fin n),
       if atStep P π m ∧ good (through π m) ∧ bad (through π m)
       then (1:ℝ) else 0))^2 ≤
    (∑ π : Equiv.Perm (Fin n), if good (through π m) then
       ((pivots P (through π m)).card : ℝ)^2 else 0) *
    (∑ π : Equiv.Perm (Fin n), if good (through π m) ∧ bad (through π m)
       then (1:ℝ) else 0) := by
  exact CliqueSubdivisions.reverse_bound P hP m good bad

theorem random_prefix (p : ℝ) (E : Finset (Fin n) → Prop) :
    prob (independent p) E =
      ∑ S : Finset (Fin n), independent p S *
        prob uniformOrder (fun π => E (reveal π S.card)) := by
  exact CliqueSubdivisions.random_prefix p E

theorem clock_concentration (D : ℕ) (hD : 4 ≤ D) (u : ℝ) (hu : 0 < u) :
    Tendsto (fun n => ∑ S : EdgeSet n, independent (edgeProb n D u) S *
      (rescaled n D S.card - u)^2) atTop (𝓝 0) := by
  exact CliqueSubdivisions.clock_concentration D hD u hu

theorem joint_count_limit {ι : Type} [Fintype ι] (D b : ι → ℕ) (hD : ∀ i, 4 ≤ D i)
    (F : (ι → ℝ) → ℝ) (hc : Continuous F)
    (hz : ∀ x, (∃ i, x i ≤ 0) → F x = 0) (hpos : PositiveLaw D b F)
    (t : ℕ → ι → ℝ) (x : ι → ℝ) (ht : ∀ i, Tendsto (fun n => t n i) atTop (𝓝 (x i))) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      ∀ i, byTime (D i) (hubs (D i) (b i)) π (t n i))) atTop (𝓝 (F x)) := by
  exact CliqueSubdivisions.joint_count_limit D b hD F hc hz hpos t x ht

theorem count_limit (D b : ℕ) (hD : 4 ≤ D) (hb : 0 < b)
    (B : ∀ n, ℝ → EdgeSet n → Prop) (hm : CoreMoments D B)
    (t : ℕ → ℝ) (x : ℝ) (ht : Tendsto t atTop (𝓝 x)) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      byTime D (hubs D b) π (t n))) atTop (𝓝 (tail (intensity D x) b)) := by
  exact CliqueSubdivisions.count_limit D b hD hb B hm t x ht

theorem first_success (H : SimpleGraph (Fin k)) (D : ℕ)
    (hH : ∀ i, 2 ≤ deg H i) (ha : Antitone (deg H)) (hd : ∀ i, deg H i ≤ D)
    (hD : 4 ≤ D) (hb : 0 < demand H D)
    (B : ∀ n, ℝ → EdgeSet n → Prop) (hm : CoreMoments D B)
    (L : ℕ → ℕ → ℕ) (hp : ProfileControl H D L) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n => ∃ m,
      arrives (hubs D (demand H D)) π m ∧ arrives (occurs H) π m ∧
      Nonempty (Router (host (reveal π m)) k (L n m)) ∧
      Contains H (host (reveal π m)) (L n m))) atTop (𝓝 1) := by
  exact CliqueSubdivisions.first_success H D hH ha hd hD hb B hm L hp

theorem joint_hit_limit {ι : Type} [Fintype ι] {v : ι → ℕ}
    (H : ∀ i, SimpleGraph (Fin (v i))) (D : ι → ℕ)
    (hH : ∀ i j, 2 ≤ deg (H i) j) (ha : ∀ i, Antitone (deg (H i)))
    (hd : ∀ i j, deg (H i) j ≤ D i) (hD : ∀ i, 4 ≤ D i)
    (hb : ∀ i, 0 < demand (H i) (D i))
    (B : ∀ (_ : ι) n, ℝ → EdgeSet n → Prop) (hm : ∀ i, CoreMoments (D i) (B i))
    (L : ι → ℕ → ℕ → ℕ) (hp : ∀ i, ProfileControl (H i) (D i) (L i))
    (F : (ι → ℝ) → ℝ) (hc : Continuous F)
    (hz : ∀ x, (∃ i, x i ≤ 0) → F x = 0)
    (hpos : PositiveLaw D (fun i => demand (H i) (D i)) F)
    (t : ℕ → ι → ℝ) (x : ι → ℝ) (ht : ∀ i, Tendsto (fun n => t n i) atTop (𝓝 (x i))) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      ∀ i, byTime (D i) (occurs (H i)) π (t n i))) atTop (𝓝 (F x)) := by
  exact CliqueSubdivisions.joint_hit_limit H D hH ha hd hD hb B hm L hp F hc hz hpos t x ht

theorem clique_hit_limit (D : ℕ) (hD : 4 ≤ D)
    (B : ∀ n, ℝ → EdgeSet n → Prop) (hm : CoreMoments D B)
    (L : ℕ → ℕ → ℕ) (hp : ProfileControl (⊤ : SimpleGraph (Fin (D+1))) D L)
    (t : ℕ → ℝ) (x : ℝ) (ht : Tendsto t atTop (𝓝 x)) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      byTime D (occurs (⊤ : SimpleGraph (Fin (D+1)))) π (t n)))
      atTop (𝓝 (tail (intensity D x) (D+1))) := by
  exact CliqueSubdivisions.clique_hit_limit D hD B hm L hp t x ht

theorem fixed_edge_limit (D : ℕ) (hD : 4 ≤ D)
    (B : ∀ n, ℝ → EdgeSet n → Prop) (hm : CoreMoments D B)
    (L : ℕ → ℕ → ℕ) (hp : ProfileControl (⊤ : SimpleGraph (Fin (D+1))) D L)
    (m : ℕ → ℕ) (x : ℝ) (ht : Tendsto (fun n => rescaled n D (m n)) atTop (𝓝 x)) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      occurs (⊤ : SimpleGraph (Fin (D+1))) (reveal π (m n))))
      atTop (𝓝 (tail (intensity D x) (D+1))) := by
  exact CliqueSubdivisions.fixed_edge_limit D hD B hm L hp m x ht

theorem profile_control (H : SimpleGraph (Fin k)) (D : ℕ) (hD : 4 ≤ D) (L : ℕ → ℕ → ℕ)
    (hg : ∀ a b ε : ℝ, 0 < a → a < b → 0 < ε →
      ∃ (good : ∀ n, Fin (n.choose 2) → EdgeSet n → Prop) (C : ℝ) (δ : ℕ → ℝ),
        0 < C ∧ (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
        (∀ᶠ n in atTop, 1 - ε ≤ prob uniformOrder (fun π : Ordering n =>
          ∀ m ∈ steps n D a b, good n m (through π m))) ∧
        ∀ᶠ n in atTop, ∀ m ∈ steps n D a b,
          (∑ π : Ordering n, if good n m (through π m) then uniformOrder π *
            ((pivots (hubs D (demand H D)) (through π m)).card : ℝ)^2 else 0) ≤
            (C * (n:ℝ)^(1/(D:ℝ)))^2 ∧
          prob uniformOrder (fun π : Ordering n => good n m (through π m) ∧
            unready H D (L n (m.val+1)) (through π m)) ≤ δ n) :
    ProfileControl H D L := by
  exact CliqueSubdivisions.profile_control H D hD L hg

theorem fixed_edge_endpoints (D : ℕ) (hD : 4 ≤ D)
    (B : ∀ n, ℝ → EdgeSet n → Prop) (hm : CoreMoments D B)
    (L : ℕ → ℕ → ℕ) (hp : ProfileControl (⊤ : SimpleGraph (Fin (D+1))) D L)
    (m : ℕ → ℕ) :
    (Tendsto (fun n => rescaled n D (m n)) atTop atBot →
      Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
        occurs (⊤ : SimpleGraph (Fin (D+1))) (reveal π (m n)))) atTop (𝓝 0)) ∧
    (Tendsto (fun n => rescaled n D (m n)) atTop atTop →
      Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
        occurs (⊤ : SimpleGraph (Fin (D+1))) (reveal π (m n)))) atTop (𝓝 1)) := by
  exact CliqueSubdivisions.fixed_edge_endpoints D hD B hm L hp m

theorem independent_edge_limit (D : ℕ) (hD : 4 ≤ D)
    (B : ∀ n, ℝ → EdgeSet n → Prop) (hm : CoreMoments D B)
    (L : ℕ → ℕ → ℕ) (hp : ProfileControl (⊤ : SimpleGraph (Fin (D+1))) D L)
    (p : ℕ → ℝ) (hprob : ∀ n, p n ∈ Set.Icc (0:ℝ) 1) (x : ℝ)
    (ht : Tendsto (fun n : ℕ => ((n:ℝ)*p n-1) * (n:ℝ)^(1/(D:ℝ))) atTop (𝓝 x)) :
    Tendsto (fun n => prob (independent (p n))
        (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1)))))
      atTop (𝓝 (tail (intensity D x) (D+1))) := by
  exact CliqueSubdivisions.independent_edge_limit D hD B hm L hp p hprob x ht

theorem independent_edge_endpoints (D : ℕ) (hD : 4 ≤ D)
    (B : ∀ n, ℝ → EdgeSet n → Prop) (hm : CoreMoments D B)
    (L : ℕ → ℕ → ℕ) (hp : ProfileControl (⊤ : SimpleGraph (Fin (D+1))) D L)
    (p : ℕ → ℝ) (hprob : ∀ n, p n ∈ Set.Icc (0:ℝ) 1) :
    (Tendsto (fun n : ℕ => ((n:ℝ)*p n-1) * (n:ℝ)^(1/(D:ℝ))) atTop atBot →
      Tendsto (fun n => prob (independent (p n))
        (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1))))) atTop (𝓝 0)) ∧
    (Tendsto (fun n : ℕ => ((n:ℝ)*p n-1) * (n:ℝ)^(1/(D:ℝ))) atTop atTop →
      Tendsto (fun n => prob (independent (p n))
        (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1))))) atTop (𝓝 1)) := by
  exact CliqueSubdivisions.independent_edge_endpoints D hD B hm L hp p hprob

theorem family_window (D R : ℕ) (I : Finset ℕ) (l L : ℕ → ℕ)
    (W : Finset (Fin (n.choose 2))) (good : Fin (n.choose 2) → EdgeSet n → Prop)
    (U δ : ℝ) (hn : 0 < n) (h : stepEstimates D R I l L W good U δ) :
    prob uniformOrder (covered D I W good) ≤
      prob uniformOrder (familyHit (n := n) D R I l L) +
      I.card * (W.card : ℝ) * (U * Real.sqrt δ / ((n:ℝ)/2)) := by
  exact CliqueSubdivisions.family_window D R I l L W good U δ hn h

theorem family_limit (D : ℕ) (R : ℕ → ℕ) (I : ℕ → Finset ℕ) (l L : ℕ → ℕ → ℕ)
    (hp : UniformProfiles D R I l L) :
    Tendsto (fun n => prob uniformOrder (familyHit (n := n) D (R n) (I n) (l n) (L n)))
      atTop (𝓝 1) := by
  exact CliqueSubdivisions.family_limit D R I l L hp

theorem growing_limit (D : ℕ) (R : ℕ → ℕ) (I : ℕ → Finset ℕ) (l L : ℕ → ℕ → ℕ)
    (hp : UniformProfiles D R I l L) (v : ℕ → ℕ) (H : ∀ n, SimpleGraph (Fin (v n)))
    (hH : ∀ᶠ n in atTop, v n ≤ R n ∧ (∀ i, 2 ≤ deg (H n) i) ∧ Antitone (deg (H n)) ∧
      (∀ i, deg (H n) i ≤ D) ∧ demand (H n) D ∈ I n)
    (m : ℕ → ℕ) (z : ℝ)
    (hc : Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      hubs D (demand (H n) D) (reveal π (m n)))) atTop (𝓝 z)) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      occurs (H n) (reveal π (m n)))) atTop (𝓝 z) := by
  exact CliqueSubdivisions.growing_limit D R I l L hp v H hH m z hc

theorem slice_variance (F : Finset (Fin n) → ℝ) (m : ℕ) (hm : 1 ≤ m) (hn : m ≤ n)
    (hF : Monotone F) (h1 : ∀ S e, F (insert e S) ≤ F S + 1) :
    (∑ π : Equiv.Perm (Fin n), uniformOrder π * F (reveal π m) ^ 2) -
      (∑ π : Equiv.Perm (Fin n), uniformOrder π * F (reveal π m)) ^ 2 ≤
    (m : ℝ) * ∑ π : Equiv.Perm (Fin n), uniformOrder π *
      (F (reveal π m) - F (reveal π (m-1))) := by
  exact CliqueSubdivisions.slice_variance F m hm hn hF h1

theorem conditioned_histogram (s R u : ℕ) (α z : ℝ) (hu : u ≤ s) (hα : 0 < α) (hz : 0 < z) :
    HasSum (conditionedMass s R u) 1 ∧
      variation (conditionedMass s R u) (poissonVector (tiltRates R α z)) ≤
        tiltCost s R u α z := by
  exact CliqueSubdivisions.conditioned_histogram s R u α z hu hα hz

theorem rare_histogram (s R : ℕ) (p : Fin (R+1) → ℝ) (hs : 0 < s)
    (hp : ∀ i, 0 ≤ p i) (hp₀ : 0 < p 0) (hsum : ∑ i, p i = 1) :
    HasSum (rareMass s p) 1 ∧
      variation (rareMass s p) (poissonVector (fun i : Fin R => s * p i.succ)) ≤
        (1 + s * (1 - p 0)) / (s * p 0) := by
  exact CliqueSubdivisions.rare_histogram s R p hs hp hp₀ hsum

theorem poisson_affinity (R : ℕ) (a b : Fin R → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    let d := ∑ i, (Real.sqrt (a i) - Real.sqrt (b i))^2
    HasSum (fun y => Real.sqrt (poissonVector a y * poissonVector b y)) (Real.exp (-d/2)) ∧
      variation (poissonVector a) (poissonVector b) ≤ Real.sqrt d := by
  exact CliqueSubdivisions.poisson_affinity R a b ha hb

theorem rate_comparison (n R : ℕ) (α z ζ δ : ℝ) (hα : 0 < α) (hz : 0 < z)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1/32) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hbase : |α - n * poissonAtom ζ 2| ≤ δ * (n * poissonAtom ζ 2))
    (htilt : |z - ζ| ≤ δ * ζ) :
    (∑ i, (Real.sqrt (tiltRates R α z i) - Real.sqrt (exactRates R n ζ i))^2) ≤
      512 * n * ζ^4 * δ^2 := by
  exact CliqueSubdivisions.rate_comparison n R α z ζ δ hα hz hζ hζ' hδ hδ' hbase htilt

theorem histogram_profile (n s R u : ℕ) (ζ δ : ℝ) (hn : 0 < n) (hu : u ≤ s)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1/32) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/4)
    (hfit : histogramProfile s R u n ζ δ) :
    variation (conditionedMass s R u) (poissonVector (exactRates R n ζ)) ≤
      32 / (n * ζ^3) + 64 * ζ + 32 * 256^2 * (n * ζ^4 * δ^2) +
        Real.sqrt (8192 * (n * ζ^4 * δ^2)) := by
  exact CliqueSubdivisions.histogram_profile n s R u ζ δ hn hu hζ hζ' hδ hδ' hfit

theorem histogram_limit (s R u : ℕ → ℕ) (ζ δ : ℕ → ℝ)
    (hprof : ∀ᶠ n in atTop, u n ≤ s n ∧ 0 < ζ n ∧ 0 ≤ δ n ∧ δ n ≤ 1/4 ∧
      histogramProfile (s n) (R n) (u n) n (ζ n) (δ n))
    (hzeta : Tendsto ζ atTop (𝓝 0))
    (hlarge : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 3) atTop atTop)
    (hsmall : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 4 * δ n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => variation (conditionedMass (s n) (R n) (u n))
      (poissonVector (exactRates (R n) n (ζ n)))) atTop (𝓝 0) := by
  exact CliqueSubdivisions.histogram_limit s R u ζ δ hprof hzeta hlarge hsmall

theorem full_poisson (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : Summable a) :
    HasSum (poissonSequence a) 1 ∧
    ∀ (R : ℕ) (x : Fin R → ℕ),
      HasSum (fun y : ℕ → ℕ => if (fun i : Fin R => y i.val) = x then poissonSequence a y else 0)
        (poissonVector (fun i : Fin R => a i.val) x) := by
  exact CliqueSubdivisions.full_poisson a ha hs

theorem histogram_cutoff (s R u : ℕ) (hu : u ≤ s) (hR : u ≤ R) :
    HasSum (completeMass s R u) 1 ∧ completeMass s R u = completeMass s u u := by
  exact CliqueSubdivisions.histogram_cutoff s R u hu hR

theorem full_histogram (s u : ℕ → ℕ) (ζ η : ℕ → ℝ)
    (hprof : ∀ᶠ n in atTop, 0 < ζ n ∧ nearProfile (s n) (u n) n (ζ n) (η n))
    (hzeta : Tendsto ζ atTop (𝓝 0)) (heta : Tendsto η atTop (𝓝 0))
    (hlarge : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 3) atTop atTop)
    (hsmall : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 4 * η n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => variation (completeMass (s n) (u n) (u n))
      (poissonSequence (degreeRates n (ζ n)))) atTop (𝓝 0) := by
  exact CliqueSubdivisions.full_histogram s u ζ η hprof hzeta heta hlarge hsmall

theorem histogram_mixture {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] (ζ : ℕ → ℝ)
    (w : ∀ n, Ω n → ℝ) (s u : ∀ n, Ω n → ℕ) (p : ∀ n, Ω n → (ℕ → ℕ) → ℝ)
    (hw : ∀ n i, 0 ≤ w n i) (hw₁ : ∀ n, ∑ i, w n i = 1)
    (hp : ∀ n i y, 0 ≤ p n i y) (hp₁ : ∀ n i, HasSum (p n i) 1)
    (hζ : ∀ᶠ n in atTop, 0 < ζ n) (hzeta : Tendsto ζ atTop (𝓝 0))
    (hlarge : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 3) atTop atTop)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      prob (w n) (fun i => ¬ nearProfile (s n i) (u n i) n (ζ n)
        (C / Real.sqrt (n * ζ n ^ 3))) ≤ ε)
    (hsimple : Tendsto (fun n => ∑ i, w n i * variation (p n i)
      (completeMass (s n i) (u n i) (u n i))) atTop (𝓝 0)) :
    Tendsto (fun n => variation (fun y => ∑ i, w n i * p n i y)
      (poissonSequence (degreeRates n (ζ n)))) atTop (𝓝 0) := by
  exact CliqueSubdivisions.histogram_mixture ζ w s u p hw hw₁ hp hp₁ hζ hzeta hlarge htight hsimple

theorem core_histogram_limit (w : ∀ n, EdgeSet n → ℝ) (ζ : ℕ → ℝ)
    (hw : ∀ n S, 0 ≤ w n S) (hw₁ : ∀ n, ∑ S, w n S = 1)
    (hζ : ∀ᶠ n in atTop, 0 < ζ n) (hzeta : Tendsto ζ atTop (𝓝 0))
    (hlarge : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 3) atTop atTop)
    (htight : TightProfiles w ζ) (hsimple : SimplicityComparison w) :
    Tendsto (fun n => variation (graphMass (w n)) (poissonSequence (degreeRates n (ζ n))))
      atTop (𝓝 0) := by
  exact CliqueSubdivisions.core_histogram_limit w ζ hw hw₁ hζ hzeta hlarge htight hsimple

theorem supply_from_histogram (D b : ℕ) (hD : 4 ≤ D) (t : ℝ) (ht : 0 < t)
    (w : ∀ n, EdgeSet n → ℝ) (ζ : ℕ → ℝ) (hw : ∀ n S, 0 ≤ w n S)
    (hζ : ∀ᶠ n in atTop, 0 < ζ n) (hzeta : Tendsto ζ atTop (𝓝 0))
    (hDmean : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ D) atTop (𝓝 ((2*t)^D)))
    (hhist : Tendsto (fun n => variation (graphMass (w n))
      (poissonSequence (degreeRates n (ζ n)))) atTop (𝓝 0)) :
    Tendsto (fun n => prob (w n) (hubs D b)) atTop (𝓝 (tail (intensity D t) b)) := by
  exact CliqueSubdivisions.supply_from_histogram D b hD t ht w ζ hw hζ hzeta hDmean hhist

theorem positive_count_limit (D b : ℕ) (hD : 4 ≤ D) (t : ℝ) (ht : 0 < t)
    (hp : PositiveProfiles D) (hs : PositiveSimplicity D) :
    Tendsto (fun n => prob (independent (edgeProb n D t)) (hubs (n := n) D b))
      atTop (𝓝 (tail (intensity D t) b)) := by
  exact CliqueSubdivisions.positive_count_limit D b hD t ht hp hs

theorem positive_clique_limit (D : ℕ) (hD : 4 ≤ D) (t : ℝ) (ht : 0 < t)
    (hp : PositiveProfiles D) (hs : PositiveSimplicity D) (hr : PositiveRouting D) :
    Tendsto (fun n => prob (independent (edgeProb n D t))
      (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1)))))
      atTop (𝓝 (tail (intensity D t) (D+1))) := by
  exact CliqueSubdivisions.positive_clique_limit D hD t ht hp hs hr

theorem fixed_marginal (D : ℕ) (hD : 4 ≤ D) (hp : PositiveProfiles D)
    (hs : PositiveSimplicity D) (hr : PositiveRouting D) (m : ℕ → ℕ) :
    let scale := fun n => rescaled n D (m n)
    let q := fun n => prob uniformOrder (fun π : Ordering n =>
      occurs (⊤ : SimpleGraph (Fin (D+1))) (reveal π (m n)))
    (∀ t : ℝ, Tendsto scale atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by
  exact CliqueSubdivisions.fixed_marginal D hD hp hs hr m

theorem independent_marginal (D : ℕ) (hD : 4 ≤ D) (hp : PositiveProfiles D)
    (hs : PositiveSimplicity D) (hr : PositiveRouting D)
    (p : ℕ → ℝ) (hprob : ∀ n, p n ∈ Set.Icc (0:ℝ) 1) :
    let scale := fun n : ℕ => ((n:ℝ)*p n-1) * (n:ℝ)^(1/(D:ℝ))
    let q := fun n => prob (independent (p n)) (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1))))
    (∀ t : ℝ, Tendsto scale atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by
  exact CliqueSubdivisions.independent_marginal D hD hp hs hr p hprob

theorem simplicity_bound (n : ℕ) (w : EdgeSet n → ℝ) (hw : ∀ S, 0 ≤ w S)
    (hc : ∀ S T, S.card = T.card → w S = w T) :
    variation (graphMass w) (coefficientMixture w) ≤
      ∑ S, w S * simplicityCost (coreSize S) (coreSurplus S) := by
  exact CliqueSubdivisions.simplicity_bound n w hw hc

theorem simplicity_of_tightness (w : ∀ n, EdgeSet n → ℝ) (ζ : ℕ → ℝ)
    (hw : ∀ n S, 0 ≤ w n S) (hw₁ : ∀ n, ∑ S, w n S = 1)
    (hc : ∀ n S T, S.card = T.card → w n S = w n T)
    (hζ : ∀ᶠ n in atTop, 0 < ζ n) (hzeta : Tendsto ζ atTop (𝓝 0))
    (hlarge : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 3) atTop atTop)
    (htight : TightProfiles w ζ) : SimplicityComparison w := by
  exact CliqueSubdivisions.simplicity_of_tightness w ζ hw hw₁ hc hζ hzeta hlarge htight

theorem positive_simplicity (D : ℕ) (hp : PositiveProfiles D) : PositiveSimplicity D := by
  exact CliqueSubdivisions.positive_simplicity D hp

theorem fixed_threshold (D : ℕ) (hD : 4 ≤ D) (hp : PositiveProfiles D)
    (hr : PositiveRouting D) (m : ℕ → ℕ) :
    let scale := fun n => rescaled n D (m n)
    let q := fun n => prob uniformOrder (fun π : Ordering n =>
      occurs (⊤ : SimpleGraph (Fin (D+1))) (reveal π (m n)))
    (∀ t : ℝ, Tendsto scale atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by
  exact CliqueSubdivisions.fixed_threshold D hD hp hr m

theorem independent_threshold (D : ℕ) (hD : 4 ≤ D) (hp : PositiveProfiles D)
    (hr : PositiveRouting D)
    (p : ℕ → ℝ) (hprob : ∀ n, p n ∈ Set.Icc (0:ℝ) 1) :
    let scale := fun n : ℕ => ((n:ℝ)*p n-1) * (n:ℝ)^(1/(D:ℝ))
    let q := fun n => prob (independent (p n)) (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1))))
    (∀ t : ℝ, Tendsto scale atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by
  exact CliqueSubdivisions.independent_threshold D hD hp hr p hprob

theorem arm_bound (D k n : ℕ) (hD : 4 ≤ D) (hk : 65536*(D+1)^4 ≤ k)
    (w : EdgeSet n → ℝ) (hw : ∀ S, 0 ≤ w S) (hw₁ : ∑ S, w S = 1)
    (hc : ∀ S T, S.card = T.card → w S = w T) :
    prob w (fun S => routeEligible D k S ∧ ¬ ∃ L, Nonempty (Router (host S) (D+1) L)) ≤
      16777216 * ((D:ℝ)+1)^6 / k := by
  exact CliqueSubdivisions.arm_bound D k n hD hk w hw hw₁ hc

theorem positive_routing (D : ℕ) (hD : 4 ≤ D) (hp : PositiveProfiles D) : PositiveRouting D := by
  exact CliqueSubdivisions.positive_routing D hD hp

theorem fixed_clique_threshold (D : ℕ) (hD : 4 ≤ D) (hp : PositiveProfiles D)
    (m : ℕ → ℕ) :
    let scale := fun n => rescaled n D (m n)
    let q := fun n => prob uniformOrder (fun π : Ordering n =>
      occurs (⊤ : SimpleGraph (Fin (D+1))) (reveal π (m n)))
    (∀ t : ℝ, Tendsto scale atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by
  exact CliqueSubdivisions.fixed_clique_threshold D hD hp m

theorem independent_clique_threshold (D : ℕ) (hD : 4 ≤ D) (hp : PositiveProfiles D)
    (p : ℕ → ℝ) (hprob : ∀ n, p n ∈ Set.Icc (0:ℝ) 1) :
    let scale := fun n : ℕ => ((n:ℝ)*p n-1) * (n:ℝ)^(1/(D:ℝ))
    let q := fun n => prob (independent (p n)) (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1))))
    (∀ t : ℝ, Tendsto scale atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by
  exact CliqueSubdivisions.independent_clique_threshold D hD hp p hprob

theorem core_concentration (ζ : ℕ → ℝ) (hζ : ∀ᶠ n in atTop, 0 < ζ n)
    (hz : Tendsto ζ atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*ζ n^3 / Real.log n) atTop atTop) :
    TightProfiles (fun n => independent (ζ n / ((n:ℝ)*(1-Real.exp (-ζ n))+ζ n))) ζ := by
  exact CliqueSubdivisions.core_concentration ζ hζ hz hg

theorem unconditional_profiles (D : ℕ) (hD : 4 ≤ D) : PositiveProfiles D := by
  exact CliqueSubdivisions.unconditional_profiles D hD

theorem fixed_clique_limit (D : ℕ) (hD : 4 ≤ D)
    (m : ℕ → ℕ) :
    let scale := fun n => rescaled n D (m n)
    let q := fun n => prob uniformOrder (fun π : Ordering n =>
      occurs (⊤ : SimpleGraph (Fin (D+1))) (reveal π (m n)))
    (∀ t : ℝ, Tendsto scale atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by
  exact CliqueSubdivisions.fixed_clique_limit D hD m

theorem independent_clique_limit (D : ℕ) (hD : 4 ≤ D)
    (p : ℕ → ℝ) (hprob : ∀ n, p n ∈ Set.Icc (0:ℝ) 1) :
    let scale := fun n : ℕ => ((n:ℝ)*p n-1) * (n:ℝ)^(1/(D:ℝ))
    let q := fun n => prob (independent (p n)) (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1))))
    (∀ t : ℝ, Tendsto scale atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by
  exact CliqueSubdivisions.independent_clique_limit D hD p hprob

theorem first_family_steps {ι : Type} [Fintype ι] {v : ι → ℕ}
    (H : ∀ i, SimpleGraph (Fin (v i))) (D : ι → ℕ)
    (hH : ∀ i j, 2 ≤ deg (H i) j) (hd : ∀ i j, deg (H i) j ≤ D i)
    (hD : ∀ i, 4 ≤ D i) (hb : ∀ i, 0 < demand (H i) (D i)) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      ∀ i, ∃ m, arrives (hubs (D i) (demand (H i) (D i))) π m ∧
        arrives (occurs (H i)) π m)) atTop (𝓝 1) := by
  exact CliqueSubdivisions.first_family_steps H D hH hd hD hb

theorem first_clique_step (D : ℕ) (hD : 4 ≤ D) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      ∃ m, arrives (hubs D (D+1)) π m ∧
        arrives (occurs (⊤ : SimpleGraph (Fin (D+1)))) π m)) atTop (𝓝 1) := by
  exact CliqueSubdivisions.first_clique_step D hD

end CliqueSubdivisionsChallenge
