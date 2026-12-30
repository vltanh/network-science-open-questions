module

public import SparseColours.Predict
public import SparseColours.Article
public import SparseColours.SlopeChord
public import SparseColours.PathCoupling
public import SparseColours.Difference
public import SparseColours.Profile
public import SparseColours.VectorObstruction
public import SparseColours.EarlyCriterion
public import SparseColours.Deviation
public import SparseColours.RepeatFinite
public import SparseColours.RepeatCorrection
public import SparseColours.RepeatMean
public import SparseColours.FixedCoefficient

public section

open SparseColours

namespace SparseColoursChallenge

open scoped BigOperators Classical
open Filter Topology

section

variable {V E : Type*} [Fintype V] [Fintype E]
variable (touch : V → E → Bool) (F G : Multiset E → ℝ)

theorem star_deletion {ρ : ℝ} (hr : 0 ≤ ρ) (hF : Monotone F) (hG : ∀ x, 0 ≤ G x)
    (aG : Antitone G) (nF : ∀ x, 0 ≤ F x)
    (hv : ∀ v, avg (hit touch v) = ρ)
    (he : ∀ e, avg (fun v => hit touch v e) = ρ)
    (T : ℕ) (x : Multiset E) :
    ∑ t ∈ Finset.range (T+1), starLoss touch F G t x ≤
      ((1+ρ)^T - 1) * ∑ t ∈ Finset.range (T+1), draws (fun z => F z * G z) (t+1) x := by
  exact SparseColours.star_deletion touch F G hr hF hG aG nF hv he T x

end

section

variable {V : Type*} [Fintype V]
variable (q : ℕ) [NeZero q]

theorem graph_deletion (n : 2 ≤ Fintype.card V) (r T : ℕ) (x : Multiset (Pair V)) :
    ∑ t ∈ Finset.range (T+1), starLoss incident (stage q r) (feasible q r) t x ≤
      ((1 + 2 / (Fintype.card V : ℝ))^T - 1) *
        ∑ t ∈ Finset.range (T+1), draws (activity q r) (t+1) x := by
  exact SparseColours.graph_deletion q n r T x

theorem charged_bound (n : 2 ≤ Fintype.card V) (r : ℕ) (x : Multiset (Pair V)) :
    avg (charged q r x) ≤ (activity q r x)^2 := by
  exact SparseColours.charged_bound q n r x

theorem test_duration {ι : Type*} (n : 2 ≤ Fintype.card V)
    (r : ℕ) (x : ι → Multiset (Pair V)) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Finset ι) :
    avg (fun e => (∑ i ∈ s, w i * charged q r (x i) e)^2) ≤
      (∑ i ∈ s, w i * activity q r (x i))^2 := by
  exact SparseColours.test_duration q n r x w hw s

end

section

variable {V : Type*} [Fintype V]
variable (q : ℕ) [NeZero q]

theorem hit_variance (hn : 2 ≤ Fintype.card V) (r n : ℕ)
    (x : Multiset (Pair V)) :
    variance (fun ω : Fin (n+1) → Pair V => total (feasible q r) x ω) ≤
      (n+1 : ℝ) * avg (fun ω : Fin n → Pair V => total (activity q r) x ω ^ 2) := by
  exact SparseColours.hit_variance q hn r n x

end

section

variable {V : Type*} [Fintype V]
variable (q : ℕ) [NeZero q]

theorem identify_fails (hq : 3 ≤ q) (x : Multiset (Pair V)) (u : V)
    (hu : u ∈ active q x) : ¬quotientOK q (opt q x) x u := by
  exact SparseColours.identify_fails q hq x u hu

theorem class_after_incident (x : Multiset (Pair V)) (e : Pair V) (v : V)
    (h : opt q (e ::ₘ x) = opt q x) :
    tied q (e ::ₘ x) e.val.1 v ↔ branch q x e.val.1 e.val.2 v := by
  exact SparseColours.class_after_incident q x e v h

theorem class_common (x : Multiset (Pair V)) (e : Pair V) (u v : V)
    (h : opt q (e ::ₘ x) = opt q x) (ha : branch q x u e.val.1 v)
    (hb : branch q x u e.val.2 v) : tied q (e ::ₘ x) u v := by
  exact SparseColours.class_common q x e u v h ha hb

end

section

variable {V : Type*} [Fintype V]
variable (R : V → Finset V) (w : ℕ → ℝ)

theorem weighted_wedges (hs : ∀ x y, y ∈ R x ↔ x ∈ R y)
    (hw : ∀ t, 0 ≤ w t) (ha : Antitone w)
    (hb : Monotone (fun t : ℕ => (t : ℝ) * w t)) :
    ∑ x, ((R x).card : ℝ)^2 * w (R x).card ≤
      2 * ∑ y, ∑ z, ((R y ∩ R z).card : ℝ) * w (R y ∩ R z).card := by
  exact SparseColours.weighted_wedges R w hs hw ha hb

end

section

variable {V : Type*} [Fintype V]
variable (q : ℕ) [NeZero q]

theorem retain_cost {x y z : Multiset (Pair V)} {vs : List V}
    (h : peelable q vs x) (hy : y ≤ x) (lo : prune vs y ≤ z) (hi : z ≤ y) :
    opt q z = opt q y := by
  exact SparseColours.retain_cost q h hy lo hi

end

theorem rank_sets (M m l r : ℕ) (h : m < M) :
    (rankSets M m l r).card = m.choose l * (M - (m+1)).choose r := by
  exact SparseColours.rank_sets M m l r h

theorem rank_mass (M l r : ℕ) :
    ∑ m ∈ Finset.range M, m.choose l * (M - (m+1)).choose r =
      M.choose (l+r+1) := by
  exact SparseColours.rank_mass M l r

theorem rank_first (M l r : ℕ) :
    ∑ m ∈ Finset.range M, (m+1) * (m.choose l * (M-(m+1)).choose r) =
      (l+1) * (M+1).choose (l+r+2) := by
  exact SparseColours.rank_first M l r

theorem rank_second (M l r : ℕ) :
    ∑ m ∈ Finset.range M, (m+2) * (m+1) * (m.choose l * (M-(m+1)).choose r) =
      (l+1) * (l+2) * (M+2).choose (l+r+3) := by
  exact SparseColours.rank_second M l r

theorem rank_cross (M l k r : ℕ) :
    ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range j,
      (i+1) * (j+2) * (i.choose l * (j-(i+1)).choose k * (M-(j+1)).choose r) =
        (l+1) * (l+k+3) * (M+2).choose (l+k+r+4) := by
  exact SparseColours.rank_cross M l k r

section

variable {A : Type*} [Fintype A]

theorem clock_moments (N u v : ℕ) (X Y : A → ℕ) (a : ℕ → ℝ)
    (h : ∀ w, 0 < X w ∧ X w ≤ Y w ∧ Y w ≤ N)
    (hu : v ≤ u) (ha : ∀ i < u, 0 < a i)
    (hx : avg (fun w => spacing Nat.cast (X w) (N+1-X w) 1) = spacing a 0 u 1)
    (hy : avg (fun w => spacing Nat.cast (Y w) (N+1-Y w) 1) = spacing a 0 v 1)
    (hxy : avg (fun w => spacing Nat.cast (X w) (Y w-X w) 1 *
          spacing Nat.cast (Y w) (N+1-Y w) 2) =
        spacing a v (u-v) 1 * spacing a 0 v 2) :
    avg (fun w => (X w : ℝ)) = ((N:ℝ)+1) * spacing a 0 u 1 ∧
    avg (fun w => (Y w : ℝ)) = ((N:ℝ)+1) * spacing a 0 v 1 ∧
    avg (fun w => (X w : ℝ) * Y w) -
      avg (fun w => (X w : ℝ)) * avg (fun w => (Y w : ℝ)) =
      avg (fun w => (X w : ℝ)) * avg (fun w => (Y w : ℝ)) *
        (((N:ℝ)+2) / (N+1) *
          (∏ i ∈ Finset.range v, (1 + 1 / (a i * (a i + 2)))) - 1) -
        avg (fun w => (X w : ℝ)) := by
  exact SparseColours.clock_moments N u v X Y a h hu ha hx hy hxy

end

theorem chain_moments (h : ℕ) (steps : List (ℕ × ℕ)) (hp : allowed h steps) :
    chainMoment h steps = ((h+1).ascFactorial (degreeSum steps) : ℝ) * chainProduct steps := by
  exact SparseColours.chain_moments h steps hp

theorem low_moment {V : Type*} [Fintype V] (q : ℕ) [NeZero q] (r : ℕ)
    (x : Multiset (Pair V)) (vs : List V) (h : ℕ → ℝ) (hz : ∀ d, q ≤ d → h d = 0) :
    (vs.map (fun v => h (star x v).card)).prod * feasible q r x =
      (vs.map (fun v => h (star x v).card)).prod * feasible q r (prune vs x) := by
  exact SparseColours.low_moment q r x vs h hz

theorem block_moment {V : Type*} [Fintype V] (q : ℕ) [NeZero q] (r : ℕ)
    (x : Multiset (Pair V)) (blocks : List (List V)) (h : List V → ℝ)
    (hz : ∀ vs, h vs ≠ 0 → peelable q vs x) :
    (blocks.map h).prod * feasible q r x =
      (blocks.map h).prod * feasible q r (prune blocks.flatten x) := by
  exact SparseColours.block_moment q r x blocks h hz

theorem lift_motif {V : Type*} (q : ℕ) (S : Finset V) (edge : V → V → Prop)
    (sym : ∀ {v w}, edge v w → edge w v) (a b : V → Fin q) (ban : Fin q → Option (Fin q))
    (inside : ∀ v ∈ S, ∀ w ∈ S, edge v w → a v ≠ a w)
    (outside : ∀ v ∉ S, ∀ w ∉ S, edge v w → b v ≠ b w)
    (attach : ∀ v ∈ S, ∀ w ∉ S, edge v w → ban (a v) = some (b w))
    (ha : ∀ d, ∃ i, ban i ≠ some d) :
    ∃ c : V → Fin q, (∀ w ∉ S, c w = b w) ∧ ∀ v w, edge v w → c v ≠ c w := by
  exact SparseColours.lift_motif q S edge sym a b ban inside outside attach ha

section

variable {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]
variable (w : A → ℝ) (z : I → A → ℝ) (b : I → ℝ)

theorem sign_bound (Y P : A → ℝ) (degree : I → ℕ) (D : ℕ) (η : ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (ho : ∀ i j, ∑ x, w x * z i x * z j x = if i = j then 1 else 0)
    (hp : ∀ x, Y x - P x = ∑ i ∈ Finset.univ.filter (fun i => D < degree i), b i * z i x) :
    (D : ℝ) * η^2 *
      (∑ x, w x * ((if Y x * P x ≤ 0 then (1:ℝ) else 0) -
                    (if Y x ^ 2 ≤ η^2 then 1 else 0))) ≤
      ∑ i, (degree i : ℝ) * (b i)^2 := by
  exact SparseColours.sign_bound w z b Y P degree D η hw ho hp

end

section

variable {V E : Type*}

theorem arc_density (X B : Finset V) (S : Finset E) (outgoing : V → Finset E) (R : ℕ)
    (hB : B ⊆ X)
    (hs : ∀ x ∈ X, outgoing x ⊆ S)
    (hp : ∀ x ∈ X, (outgoing x).Nonempty)
    (hb : ∀ x ∈ B, R + 1 ≤ (outgoing x).card)
    (he : ∀ e ∈ S, (X.filter (fun x => e ∈ outgoing x)).card ≤ 2)
    (hc : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ e ∈ outgoing x, e ∈ outgoing y →
      ∃ f ∈ outgoing y, f ≠ e) :
    2 * X.card + (R - 1) * B.card ≤ 2 * S.card := by
  exact SparseColours.arc_density X B S outgoing R hB hs hp hb he hc

end

section

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
variable {F : ℝ → ℝ} {C : ℝ} {z : ∀ n, Ω n → ℝ} {x y p : ℕ → ℝ}

theorem extreme_tests (hF : WindowKernel F) (hC : 0 ≤ C)
    (hz : ∀ n, avg (fun a => (z n a)^2) ≤ C)
    (h : Tendsto (fun n => p n - mix F (z n) (x n)) atTop (𝓝 0)) :
    (Tendsto p atTop (𝓝 0) ↔ Tendsto x atTop atBot) ∧
      (Tendsto p atTop (𝓝 1) ↔ Tendsto x atTop atTop) := by
  exact SparseColours.extreme_tests hF hC hz h

theorem interior_test {u : ℝ} (hF : WindowKernel F) (hC : 0 ≤ C)
    (hz : ∀ n, avg (fun a => (z n a)^2) ≤ C) (hu : 0 < u) (hu' : u < 1)
    (h : Tendsto (fun n => p n - mix F (z n) (x n)) atTop (𝓝 0))
    (hy : Tendsto (fun n => mix F (z n) (y n)) atTop (𝓝 u)) :
    Tendsto p atTop (𝓝 u) ↔ Tendsto (fun n => x n - y n) atTop (𝓝 0) := by
  exact SparseColours.interior_test hF hC hz hu hu' h hy

theorem quantile_gap {u v : ℝ} (hF : WindowKernel F) (hC : 0 ≤ C)
    (hz : ∀ n, avg (fun a => (z n a)^2) ≤ C) (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (hx : Tendsto (fun n => mix F (z n) (x n)) atTop (𝓝 u))
    (hy : Tendsto (fun n => mix F (z n) (y n)) atTop (𝓝 v)) :
    ∃ a b : ℝ, 0 < a ∧ ∀ᶠ n in atTop, a ≤ y n - x n ∧ y n - x n ≤ b := by
  exact SparseColours.quantile_gap hF hC hz hu huv hv hx hy

end

theorem exponential_occupation (Γ : ℕ) :
    ∃ t : ℝ, 0 < t ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      avg (fun ω : Fin L → Pair V => Real.exp (t * total (activity q r) 0 ω)) ≤ 2 := by
  exact SparseColours.Occ.exponential_occupation Γ

theorem capped_variance (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      variance (fun ω : Fin L → Pair V => total (feasible q r) 0 ω) ≤ C * L := by
  exact SparseColours.Occ.capped_variance Γ

theorem simple_occupation (Γ : ℕ) :
    ∃ t B : ℝ, 0 < t ∧ 0 < B ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      L ≤ (Fintype.card V).choose 2 →
      avg (fun ω : Fresh V L => Real.exp (t * total (activity q r) 0 ω.val)) ≤ B := by
  exact SparseColours.Occ.simple_occupation Γ

theorem simple_variance (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ r : ℕ, r ≤ R * Fintype.card V →
      variance (fun ω : Fresh V ((Fintype.card V).choose 2) =>
        total (feasible q r) 0 ω.val) ≤ C * (Fintype.card V : ℝ) := by
  exact SparseColours.Occ.simple_variance q hq R

theorem simple_atom (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 4 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r m : ℕ, m ≤ Γ * Fintype.card V →
      m < (Fintype.card V).choose 2 →
      failureProb V q r (m+1) - failureProb V q r m ≤ C / Real.sqrt (Fintype.card V) := by
  exact SparseColours.Occ.simple_atom Γ

theorem sharp_window (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ (c C : ℝ) (N : ℕ), 0 < c ∧ 0 < C ∧ ∀ {V : Type} [Fintype V],
      N ≤ Fintype.card V → ∀ r : ℕ, r ≤ R * Fintype.card V →
      c * Real.sqrt (Fintype.card V) ≤
          (crossingQuantile V q r b : ℝ) - crossingQuantile V q r a ∧
      (crossingQuantile V q r b : ℝ) - crossingQuantile V q r a ≤
          C * Real.sqrt (Fintype.card V) := by
  exact SparseColours.Occ.sharp_window q hq R ha hab hb

theorem linear_lower (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ {V : Type} [Fintype V],
      N ≤ Fintype.card V → ∀ r : ℕ, r ≤ R * Fintype.card V →
      c * (Fintype.card V : ℝ) ≤
        variance (fun ω : Fresh V ((Fintype.card V).choose 2) =>
          total (feasible q r) 0 ω.val) := by
  exact SparseColours.Occ.linear_lower q hq R

theorem uniform_occupation (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ t B : ℝ, 0 < t ∧ 0 < B ∧ ∀ {V : Type} [Fintype V], 2*q ≤ Fintype.card V →
      ∀ r : ℕ, r ≤ R * Fintype.card V →
      (∀ L : ℕ, avg (fun ω : Fin L → Pair V =>
        Real.exp (t * total (activity q r) 0 ω)) ≤ B) ∧
      (∀ L : ℕ, L ≤ (Fintype.card V).choose 2 → avg (fun ω : Fresh V L =>
        Real.exp (t * total (activity q r) 0 ω.val)) ≤ B) := by
  exact SparseColours.Occ.uniform_occupation q hq R

theorem restart_mean (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 2*q ≤ Fintype.card V →
      ∀ r : ℕ, r ≤ R * Fintype.card V →
      Tendsto (fun m => draws (feasible q r) m (0 : Multiset (Pair V))) atTop (𝓝 0) ∧
      ∃ s : ℝ, s ≤ C ∧ IsLUB (Set.range (fun p : ℕ × ℕ =>
        restartPart V q r p.1 p.2)) s ∧
      Tendsto (fun m => restartPart V q r m m) atTop (𝓝 s) := by
  exact SparseColours.Occ.restart_mean q hq R

theorem increasing_occupation (Γ : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      ∀ W : Multiset (Pair V) → ℝ, Monotone W → 0 ≤ W 0 →
      (∑ m ∈ Finset.range (L+1), draws (fun x => activity q r x * W x) m 0) ≤
        K * (W 0 + ∑ m ∈ Finset.range L, draws (fun x =>
          avg fun e => if opt q (e ::ₘ x) ≤ r then W (e ::ₘ x) - W x else 0) m 0) := by
  exact SparseColours.Occ.increasing_occupation Γ

theorem late_independent (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      let H : (Fin L → Pair V) → ℝ := total (feasible q r) 0
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        avg (fun ω => Real.exp (t * (H ω - avg H))) ≤ Real.exp (C * L * t^2) := by
  exact SparseColours.Occ.late_independent Γ

theorem late_simple (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R Γ : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ r : ℕ, r ≤ R * Fintype.card V →
      let H : Fresh V ((Fintype.card V).choose 2) → ℝ :=
        fun ω => total (feasible q r) 0 ω.val
      ∀ z : ℝ, 0 ≤ z → z ≤ Γ * (Fintype.card V : ℝ) →
        avg (fun ω => if avg H + z ≤ H ω then 1 else 0) ≤
          C * Real.exp (-c * z^2 / Fintype.card V) := by
  exact SparseColours.Occ.late_simple q hq R Γ

theorem stage_second (q : ℕ) [NeZero q] {V : Type} [Fintype V]
    (hn : 2 ≤ Fintype.card V) (j L : ℕ) :
    (j+1:ℝ) * avg (fun ω : Fin (L+1) → Pair V =>
      (total (feasible q (j+1)) 0 ω - total (feasible q j) 0 ω)^2) ≤
    (L+1:ℝ) * avg (fun ω : Fin L → Pair V => total (activity q j) 0 ω ^ 2) := by
  exact SparseColours.Occ.stage_second q hn j L

theorem budget_stability (Γ : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r s L : ℕ, r ≤ s → L ≤ Γ * Fintype.card V →
      avg (fun ω : Fin L → Pair V =>
        total (feasible q s) 0 ω - total (feasible q r) 0 ω) ≤
        K * Real.sqrt L * (Real.sqrt s - Real.sqrt r) := by
  exact SparseColours.Occ.budget_stability Γ

theorem threshold_location (q : ℕ) [NeZero q] (hq : 3 ≤ q) {s : ℝ} (hs : 0 ≤ s) :
    1/2 < threshold q s ∧
    (∀ r : ℕ → ℕ, Tendsto (fun n => (r n:ℝ) / n) atTop (𝓝 s) →
      Tendsto (fun n => meanAt q n (r n) / n) atTop (𝓝 (threshold q s))) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      meanAt q n ⌊s*n⌋₊ ≤ threshold q s * n + C * Real.sqrt n + 1 := by
  exact SparseColours.Occ.threshold_location q hq hs

theorem budget_curve (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ R →
      y-x ≤ threshold q y - threshold q x ∧
      threshold q y - threshold q x ≤ C * (Real.sqrt y - Real.sqrt x) := by
  exact SparseColours.Occ.budget_curve q hq R

theorem failure_sides (q : ℕ) [NeZero q] (hq : 3 ≤ q) {s c : ℝ} (hs : 0 ≤ s)
    {m r : ℕ → ℕ} (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 c))
    (hr : Tendsto (fun n => (r n:ℝ) / n) atTop (𝓝 s)) :
    (c < threshold q s →
      Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 0)) ∧
    (threshold q s < c →
      Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 1)) := by
  exact SparseColours.Occ.failure_sides q hq hs hm hr

theorem critical_probabilities (q : ℕ) [NeZero q] (hq : 3 ≤ q) {s u : ℝ}
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hu' : u ≤ 1)
    {r : ℕ → ℕ} (hr : Tendsto (fun n => (r n:ℝ) / n) atTop (𝓝 s)) :
    ∃ m : ℕ → ℕ, (∀ n, m n ≤ n.choose 2) ∧
      Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 (threshold q s)) ∧
      Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 u) := by
  exact SparseColours.Occ.critical_probabilities q hq hs hu hu' hr

theorem quadratic_onset (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    ∃ b C c : ℝ, 0 < b ∧ 0 < C ∧ 0 < c ∧
      ∀ n m r : ℕ, ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      (threshold q 0 + δ) * n ≤ m → (r:ℝ) ≤ b*δ^2*n →
      1 - failureProb (Fin n) q r m ≤ C * Real.exp (-c*δ^2*n) := by
  exact SparseColours.Occ.quadratic_onset q hq

theorem palette_separation :
    (∀ (q : ℕ) [NeZero q], 3 ≤ q → threshold q 0 < threshold (q+1) 0) ∧
    Tendsto (fun q : ℕ => threshold (q+1) 0) atTop atTop := by
  exact SparseColours.Occ.palette_separation

theorem palette_bound :
    Real.sqrt 5 / 4 ≤ threshold 3 0 ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      Real.sqrt (threshold q 0 * (threshold q 0 + 1)) ≤ threshold (q+1) 0 := by
  exact SparseColours.Occ.palette_bound

theorem local_mass (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      ∀ m : ℕ, |(m:ℝ) - meanAt q n r| ≤ δ*n →
      let p := failureProb (Fin n) q r (m+1) - failureProb (Fin n) q r m
      c * Real.exp (-C * ((m:ℝ) - meanAt q n r)^2 / n) / Real.sqrt n ≤ p ∧
        p ≤ C / Real.sqrt n := by
  exact SparseColours.Occ.local_mass q hq R

theorem two_tails (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      ∀ m : ℕ, |(m:ℝ) - meanAt q n r| ≤ δ*n →
      let p := failureProb (Fin n) q r m
      let u := ((m:ℝ) - meanAt q n r)^2 / n
      c * Real.exp (-C * u) ≤ min p (1-p) ∧
        (meanAt q n r ≤ m → 1-p ≤ C * Real.exp (-c * u)) := by
  exact SparseColours.Occ.two_tails q hq R

theorem critical_extremes (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ)
    {m r : ℕ → ℕ} (hr : ∀ᶠ n in atTop, r n ≤ R*n) :
    (Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 0) ↔
      Tendsto (fun n => ((m n:ℝ) - meanAt q n (r n)) / Real.sqrt n) atTop atBot) ∧
    (Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 1) ↔
      Tendsto (fun n => ((m n:ℝ) - meanAt q n (r n)) / Real.sqrt n) atTop atTop) := by
  exact SparseColours.Occ.critical_extremes q hq R hr

theorem critical_interior (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ)
    {m r : ℕ → ℕ} (hr : ∀ᶠ n in atTop, r n ≤ R*n) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 u) ↔
      Tendsto (fun n => ((m n:ℝ) - crossingQuantile (Fin n) q (r n) u) /
        Real.sqrt n) atTop (𝓝 0) := by
  exact SparseColours.Occ.critical_interior q hq R hr hu hu'

theorem floor_probability (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ R →
      c ≤ failureProb (Fin n) q ⌊s*n⌋₊ ⌊threshold q s*n⌋₊ := by
  exact SparseColours.Occ.floor_probability q hq R

theorem odd_obstruction {m : ℕ → ℕ} {c : ℝ} (hc : 1/2 < c)
    (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => failureProb (Fin n) 2 0 (m n)) atTop (𝓝 1) := by
  exact SparseColours.Occ.odd_obstruction hc hm

theorem typical (q : ℕ) [NeZero q] (hq : 3 ≤ q) {m : ℕ → ℕ} {c : ℝ}
    (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 c))
    (hl : lowerBoundary q < c) (hu : c < threshold q 0) :
    Tendsto (fun n => chromaticProb n (m n) q) atTop (𝓝 1) := by
  exact SparseColours.Occ.typical q hq hm hl hu

theorem critical_choices (q : ℕ) [NeZero q] (hq : 3 ≤ q) {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 (threshold q 0))) :
    Tendsto (fun n => chromaticProb n (m n) q + chromaticProb n (m n) (q+1)) atTop (𝓝 1) ∧
    (Tendsto (fun n => chromaticProb n (m n) q) atTop (𝓝 1) ↔
      Tendsto (fun n => ((m n:ℝ) - meanAt q n 0) / Real.sqrt n) atTop atBot) ∧
    (Tendsto (fun n => chromaticProb n (m n) (q+1)) atTop (𝓝 1) ↔
      Tendsto (fun n => ((m n:ℝ) - meanAt q n 0) / Real.sqrt n) atTop atTop) ∧
    ∀ u : ℝ, 0 < u → u < 1 →
      (Tendsto (fun n => chromaticProb n (m n) (q+1)) atTop (𝓝 u) ↔
        Tendsto (fun n => ((m n:ℝ) - crossingQuantile (Fin n) q 0 u) /
          Real.sqrt n) atTop (𝓝 0)) := by
  exact SparseColours.Occ.critical_choices q hq hm

theorem critical_mixture (q : ℕ) [NeZero q] (hq : 3 ≤ q) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ m : ℕ → ℕ, (∀ n, m n ≤ n.choose 2) ∧
      Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 (threshold q 0)) ∧
      Tendsto (fun n => chromaticProb n (m n) q) atTop (𝓝 (1-u)) ∧
      Tendsto (fun n => chromaticProb n (m n) (q+1)) atTop (𝓝 u) := by
  exact SparseColours.Occ.critical_mixture q hq hu hu'

theorem floor_chromatic (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ chromaticProb n ⌊threshold q 0 * n⌋₊ (q+1) := by
  exact SparseColours.Occ.floor_chromatic q hq

theorem sensitivity (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m < Γ*n →
      ∀ F : Multiset (Pair (Fin n)) → ℝ, ignoresLeaves F →
      let X := fun ω : Fresh (Fin n) m => F (edgeBag ω)
      let Y := fun ω : Fresh (Fin n) (m+1) => F (edgeBag ω)
      n * (avg X - avg Y)^2 ≤ C * (variance X + variance Y) := by
  exact SparseColours.Occ.sensitivity Γ

theorem hellinger (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m < Γ*n →
      ∀ {A : Type} [Fintype A] (F : Multiset (Pair (Fin n)) → A), ignoresLeaves F →
      n * ∑ a : A, (Real.sqrt (statLaw m F a) - Real.sqrt (statLaw (m+1) F a))^2 ≤ C := by
  exact SparseColours.Occ.hellinger Γ

theorem relative_mass (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m < Γ*n →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r : ℕ,
      let p := failureProb (Fin n) q r m
      let p' := failureProb (Fin n) q r (m+1)
      n * (p' - p)^2 ≤ C * min p' (1-p) := by
  exact SparseColours.Occ.relative_mass Γ

theorem late_mass (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      ∀ m : ℕ, meanAt q n r ≤ m → (m:ℝ) - meanAt q n r ≤ δ*n →
      let p := failureProb (Fin n) q r (m+1) - failureProb (Fin n) q r m
      let z := ((m:ℝ) - meanAt q n r)^2/n
      c * Real.exp (-C*z) ≤ Real.sqrt n * p ∧ Real.sqrt n * p ≤ C * Real.exp (-c*z) := by
  exact SparseColours.Occ.late_mass q hq R

theorem uniform_location (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s → s ≤ R → ∀ n : ℕ,
      meanAt q n ⌊s*n⌋₊ ≤ threshold q s * n + C * Real.sqrt n + 1 := by
  exact SparseColours.Occ.uniform_upper hq R

theorem stopped_weight (Γ : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      ∀ W : Multiset (Pair V) → ℝ, Monotone W → 0 ≤ W 0 →
      avg (fun ω : Fin L → Pair V => total (fun x => activity q r x * W x) 0 ω) ≤
        K * avg (fun ω : Fin L → Pair V => W (lastSuccess q r 0 ω)) := SparseColours.Occ.stopped_weight Γ

theorem main_answer : MainAnswer := SparseColours.Occ.main_answer

theorem location_law : LocationLaw := SparseColours.Occ.location_law

theorem local_law : LocalLaw := SparseColours.Occ.local_law

theorem critical_tests : CriticalTests := SparseColours.Occ.critical_tests

theorem chromatic_law : ChromaticLaw := SparseColours.Occ.chromatic_law

theorem crossing_window : CrossingWindow := SparseColours.Occ.crossing_window

theorem defect_curve : DefectCurve := SparseColours.Occ.defect_curve

theorem occupation_estimates : OccupationEstimates := SparseColours.Occ.occupation_estimates

theorem leaf_comparison : LeafComparison := SparseColours.Occ.leaf_comparison

theorem binomial_shift : BinomialShift := SparseColours.Shift.binomial_shift

theorem sharp_differences : SharpDifferences := SparseColours.sharp_differences binomial_shift

theorem budget_slope : BudgetSlope := SparseColours.Occ.budget_slope

theorem chord_limit : ChordLimit := SparseColours.Occ.chord_limit

theorem joint_shift : SharpJointShift := SparseColours.joint_shift binomial_shift

theorem shift_obstruction : ShiftObstruction := SparseColours.shift_obstruction

theorem early_law : EarlyLaw := SparseColours.Early.early_law

theorem profile_law : ProfileLaw := SparseColours.profile_law sharp_differences

theorem surplus_witness {V : Type} [Fintype V] (q : ℕ) [NeZero q] (hq : 3 ≤ q)
    (x : Multiset (Pair V)) (hs : (x.map (fun e => ({e.val.1,e.val.2} : Finset V))).Nodup) :
    ∃ F : Finset (Finset V), (∀ S ∈ F, S.Nonempty) ∧
      (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
      opt q x = ∑ S ∈ F, opt q (insideSet S x) ∧
      ∀ S ∈ F, 1 ≤ opt q (insideSet S x) ∧
        S.card + q * opt q (insideSet S x) ≤ (insideSet S x).card + (if q = 3 then 1 else 0) :=
  SparseColours.surplus_witness q hq x hs

theorem sparse_deviation : SparseDeviation := SparseColours.Deviation.sparse_deviation

theorem repeat_count (q : ℕ) [NeZero q] (n r k d : ℕ) (hk : k < n.choose 2) :
    (avg fun ω : Fresh (Fin n) k =>
      draws (fun x => ∑ i : Fin k, charged q r x (ω.val i)) d (edgeBag ω)) =
      (k:ℝ) * (mixedSurvival q n r k d - mixedSurvival q n r (k+1) d) -
      (n.choose 2:ℝ) * (mixedSurvival q n r k (d+1) - mixedSurvival q n r (k+1) d) :=
  Repeated.repeat_count q n r k d hk

theorem repeat_step : RepeatStep := Repeated.repeat_step

theorem sampling_law : SamplingLaw := Repeated.comparison

theorem sampling_mean : SamplingMean := SparseColours.sampling_mean

theorem repeat_correction : RepeatCorrection := SparseColours.repeat_correction repeat_step sharp_differences

theorem repeat_correction_lower (q : ℕ) [NeZero q] (hq : 3 ≤ q) (B : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      |(m:ℝ) - meanAt q n 0| ≤ B * Real.sqrt n →
      b / Real.sqrt n ≤ failureProb (Fin n) q 0 (m+1) - drawFailure q n 0 (m+1) := SparseColours.repeat_correction_lower repeat_correction q hq B

theorem fixed_budget : Fixed.FixedBudget := Fixed.fixed_budget

theorem fixed_core : Fixed.CoreLaw := Fixed.core_law

theorem clique_coefficient : Fixed.CliqueCoefficient := Fixed.clique_coefficient

end SparseColoursChallenge
