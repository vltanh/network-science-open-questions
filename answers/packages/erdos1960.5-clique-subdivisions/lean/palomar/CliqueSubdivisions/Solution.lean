module

public import CliqueSubdivisions.Pivot
public import CliqueSubdivisions.Histogram
public import CliqueSubdivisions.BareRouting
public import CliqueSubdivisions.BareNormal
public import CliqueSubdivisions.ForestFull
public import CliqueSubdivisions.ArrivalPaths
public import CliqueSubdivisions.ExpClock
public import CliqueSubdivisions.GrowingNormal
public import CliqueSubdivisions.LengthArrival
public import CliqueSubdivisions.BareAdjacent

public section

namespace CliqueSubdivisionsChallenge

open CliqueSubdivisions Finset Filter Topology
open Bare Arrival GrowingPivot.Bracket MeasureTheory ProbabilityTheory
open CliqueSubdivisions.Arrival.Exponential
open scoped BigOperators Classical

variable {n k : ℕ}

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

theorem necessary (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n)) (L : ℕ)
    (hH : ∀ i, 2 ≤ deg H i) (hp : Contains H G L) (d : ℕ) :
    demand H d ≤ supply G d := by
  exact CliqueSubdivisions.necessary H G L hH hp d

theorem full_poisson (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : Summable a) :
    HasSum (poissonSequence a) 1 ∧
    ∀ (R : ℕ) (x : Fin R → ℕ),
      HasSum (fun y : ℕ → ℕ => if (fun i : Fin R => y i.val) = x then poissonSequence a y else 0)
        (poissonVector (fun i : Fin R => a i.val) x) := by
  exact CliqueSubdivisions.full_poisson a ha hs

theorem full_histogram (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) :
    Tendsto (fun n => variation (graphMass (w n))
      (poissonSequence (degreeRates n (z n)))) atTop (𝓝 0) := by
  exact Bare.full_histogram z w hz hs hw

theorem degree_comparison (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/16)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) :
    Tendsto (fun n => prob (w n) (fun S =>
      (∀ k : ℕ, k ≤ roots n (z n) δ → ∀ H : SimpleGraph (Fin k), (∀ i, 2 ≤ deg H i) →
        (occurs H S ↔ ∀ d, demand H d ≤ supply (host S) d) ∧
        (occurs H S → ∃ L : ℕ, (L:ℝ) ≤ (1+12*δ)*reach n (z n) ∧ Contains H (host S) L)) ∧
      ¬ close (roots n (z n) δ) ⌊(1-8*δ)*reach n (z n)⌋₊ S)) atTop (𝓝 1) := by
  exact Bare.degree_comparison z w δ hδ hδ' hz hs hg hw

theorem tcl_iff {n k : ℕ} (S : EdgeSet n) :
    k ≤ tcl S ↔ occurs (⊤ : SimpleGraph (Fin k)) S := by
  exact Bare.tcl_iff S

theorem maximum_clique (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) :
    Tendsto (fun n => prob (w n) (fun S =>
      IsGreatest {k : ℕ | 4 ≤ k ∧ hubs (k-1) k S} (tcl S))) atTop (𝓝 1) := by
  exact Bare.maximum_clique z w hz hs hg hw (Bare.profiles z w hz hs hg hw)

theorem uniform_tcl (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ d : ℕ, 3 ≤ d →
      |prob (w n) (fun S => d+1 ≤ tcl S) - tail (Λ n (z n) d) (d+1)| < ε := by
  exact Bare.uniform_tcl z w hz hs hg hw (Bare.profiles z w hz hs hg hw)

theorem tcl_normal (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n))
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop) (x : ℝ)
    (hx : Tendsto (fun n => (Λ n (z n) (d n) - (d n + 1 : ℕ)) / Real.sqrt (d n + 1 : ℕ))
      atTop (𝓝 x)) :
    Tendsto (fun n => prob (w n) (fun S => d n + 1 ≤ tcl S)) atTop
      (𝓝 ((ProbabilityTheory.gaussianReal 0 1).real (Set.Iic x))) := by
  exact Bare.tcl_normal z w hz hs hg hw (Bare.profiles z w hz hs hg hw) d hd x hx

theorem adjacent (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ a : ℕ,
      IsLeast {d : ℕ | 4 ≤ d ∧ Λ n (z n) d / (d+1:ℕ) ≤ (Real.sqrt (z n))⁻¹} a ∧
      ∀ E : ℕ → Prop, |prob (w n) (fun S => E (tcl S)) -
        (let p := tail (Λ n (z n) a) (a+1)
         (if E a then 1-p else 0) + (if E (a+1) then p else 0))| ≤ ε := by
  exact Bare.adjacent z w hz hs hg hw

theorem gap_law (d i : ℕ) : MeasurePreserving (gap d i) law (expMeasure 1) := by
  exact Exponential.gap_law d i

theorem gap_independent : iIndepFun (fun p : ℕ × ℕ => gap p.1 p.2) law := by
  exact Exponential.gap_independent

theorem joint_tv {m : ℕ} (D : Fin (m+1) → ℕ) (t : Fin (m+1) → ℝ) (h : Schedule D t)
    (M : ℕ → Fin (m+1) → ℕ)
    (hM : ∀ i, Tendsto (fun n => rescaled n (D i) (M n i)) atTop (𝓝 (t i)))
    (E : ℕ → (Fin (m+1) → ℕ) → Prop) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      E n (fun i => supply (host (reveal π (M n i))) (D i))) -
        law.real {ω | E n (fun i => Exponential.count (D i) (t i) ω)}) atTop (𝓝 0) := by
  simpa only [Exponential.counts_law D t h] using Arrival.joint_tv D t h M hM E

theorem joint_paths {r : ℕ} (D : Fin r → ℕ) (T : ℝ)
    (hr : 0 < r) (hD : StrictMono D) (hd : ∀ a, 4 ≤ D a) (hT : 0 < T)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Ordering n → Prop, ∃ S : Set Ω, MeasurableSet S ∧
      prob uniformOrder E ≤ law.real S + ε ∧
      ∀ ω ∈ S, ∃ π, E π ∧ ∃ φ : ℝ ≃o ℝ, (∀ t ≤ 0, φ t = t) ∧ φ T = T ∧
        ∀ t ≤ T, |φ t - t| ≤ ε ∧ ∀ i,
          supply (host (reveal π ⌊((n:ℝ)+t*width n (D i))/2⌋₊)) (D i) =
            Exponential.count (D i) (φ t) ω := by
  exact Arrival.paths_through D T hr hD hd hT Exponential.count_measurable
    (Exponential.regular_ae T) Exponential.counts_law ε hε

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

theorem joint_gamma {m : ℕ} (d : Fin (m+1) → ℕ) (t : Fin (m+1) → ℝ)
    (h : Schedule d t) (u : ℕ → Fin (m+1) → ℝ)
    (hu : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (t i)))
    {v : Fin (m+1) → ℕ} (H : ∀ i, SimpleGraph (Fin (v i)))
    (hH : ∀ i j, 2 ≤ deg (H i) j) (hd : ∀ i j, deg (H i) j ≤ d i)
    (hb : ∀ i, 0 < demand (H i) (d i)) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      ∀ i, byTime (d i) (occurs (H i)) π (u n i))) atTop
        (𝓝 (law.real {ω | ∀ i, lag (d i) (demand (H i) (d i)) ω ≤ t i})) := by
  exact Arrival.gamma_of_clocks d t h u hu H hH hd hb
    (Exponential.regular_ae 0) (Exponential.clocks_law d t h)

theorem first_lengths (D : ℕ) (hD : 4 ≤ D) (α δ : ℝ) (hp : 0 < α)
    (hd : 0 < δ) (hd' : δ ≤ 1/16) (h₁ : α * (2*((D:ℝ)+1)) ≤ 1)
    (h₂ : α*32*(D:ℝ) ≤ (D-3)*δ) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      ∀ R : ℕ, R ≤ ⌊(n:ℝ)^α⌋₊ → ∀ H : SimpleGraph (Fin R), (∀ i, 2 ≤ deg H i) →
      (∀ i, deg H i ≤ D) → 0 < demand H D →
      ∃ m, arrives (hubs D (demand H D)) π m ∧ arrives (occurs H) π m ∧
        let z := stepZ n m
        let G := host (reveal π m)
        0 < z ∧ (∃ L : ℕ, (L:ℝ) ≤ (1+12*δ)*reach n z ∧ Contains H G L) ∧
        ∀ L, ∀ P : Model H G L, ∀ i j, ∀ e : H.Adj i j, deg H i = D → deg H j = D →
          (1-8*δ)*reach n z < (P.path i j e).len)) atTop (𝓝 1) := by
  exact GrowingPivot.Length.first_lengths D hD α δ hp hd hd' h₁ h₂

theorem growing_arrival_limit (D : ℕ) (hD : 4 ≤ D) (b : ℕ → ℕ) (hb : Tendsto b atTop atTop)
    (hs : Tendsto (fun n => (b n:ℝ)^(D+1)/n) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n => ∃ m,
      arrives (hubs D (b n)) π m ∧ growthScale n D (b n) m ≤ x)) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Iic x))) := by
  exact CliqueSubdivisions.growing_arrival_limit D hD b hb hs x

theorem growing_normal (D : ℕ) (hD : 4 ≤ D) (α : ℝ) (hα : 0 < α)
    (hmax : α ≤ min (1/(2*((D:ℝ)+1))) (((D:ℝ)-3)/(512*D))) (k : ℕ → ℕ)
    (H : ∀ n, SimpleGraph (Fin (k n))) (b : ℕ → ℕ) (hb : Tendsto b atTop atTop)
    (hg : ∀ᶠ n in atTop, k n ≤ ⌊(n:ℝ)^α⌋₊ ∧ (∀ i, 2 ≤ deg (H n) i) ∧
      (∀ i, deg (H n) i ≤ D) ∧ demand (H n) D = b n) (x : ℝ) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n => ∃ m,
      arrives (occurs (H n)) π m ∧ growthScale n D (b n) m ≤ x)) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Iic x))) := by
  exact Arrival.growing_normal D hD α hα hmax k H b hb hg x

end CliqueSubdivisionsChallenge
