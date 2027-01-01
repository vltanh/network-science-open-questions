module

public import CliqueSubdivisions.ArrivalRates
public import CliqueSubdivisions.ArrivalWindow
public import CliqueSubdivisions.Tagged
public import CliqueSubdivisions.ArrivalAgreement
public import CliqueSubdivisions.Contact

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Arrival

variable {m n : ℕ} {D : Fin (m+1) → ℕ} {t : Fin (m+1) → ℝ}
  {Ω : Type} [Fintype Ω] {w : ℕ → Ω → ℝ} {cut : Fin (m+1) → Ω → Prop}

/-- Nested observations of independent edge tags in the prescribed windows. -/
structure Experiment (D : Fin (m+1) → ℕ) (t : Fin (m+1) → ℝ)
    (w : ℕ → Ω → ℝ) (cut : Fin (m+1) → Ω → Prop) : Prop extends Schedule D t where
  mass : ∀ n, ∑ a, w n a = 1
  nn : ∀ n a, 0 ≤ w n a
  nested : ∀ i j, i ≤ j → ∀ a, cut i a → cut j a
  window : ∀ i, Window (D i) (t i) (fun n => prob (w n) (cut i))

/-- The graph at the last observation of degree D j is repeated thereafter. -/
def active (S : Fin (m+1) → EdgeSet n) (j i : Fin (m+1)) := cyc (S (min i j))

def avoid (D : Fin (m+1) → ℕ) (S : Fin (m+1) → EdgeSet n) (j i : Fin (m+1)) :=
  if D (min i j) = D j then badContact (S (min i j)) else active S j i

def clash (S : Fin (m+1) → EdgeSet n) (j i : Fin (m+1)) (x y : Fin n) :=
  y ∈ cluster (S (min i j)) x

def Regular (D : Fin (m+1) → ℕ) (t : Fin (m+1) → ℝ) (j : Fin (m+1))
    (ε : ℝ) (S : Fin (m+1) → EdgeSet n) : Prop :=
  ∀ i, Nice n (D j) (D (min i j)) (t (min i j)) ε (S (min i j))

lemma regular_bounds {S : Fin (m+1) → EdgeSet n} {j : Fin (m+1)} {ε : ℝ}
    (h : Regular D t j ε S) :
    (∀ i, |(active S j i).card / width n (D j) - level D t j i| ≤ ε) ∧
    (∀ i, (avoid D S j i).card / width n (D j) ≤ ε) ∧
    (∀ i x, (univ.filter (clash S j i x)).card / width n (D j) ≤ ε) := by
  refine ⟨fun i => (h i).1,?_,?_⟩
  · intro i
    unfold avoid
    split
    · exact (h i).2.1
    next he =>
      have hi := (h i).1
      rw [ite_eq_right he,sub_zero] at hi
      exact (le_abs_self _).trans hi
  intro i x
  have he : univ.filter (clash S j i x) = cluster (S (min i j)) x := by
    ext y
    simp [clash]
  rw [he]
  exact (h i).2.2 x

namespace Experiment

variable (h : Experiment D t w cut)
include h

lemma nonneg (k : ℕ) (x : Tags Ω n) : 0 ≤ tagWeight (w k) x :=
  prod_nonneg fun _ _ => h.nn _ _

lemma monotone (x : Tags Ω n) : Monotone (seen cut x) := by
  intro i j hij e he
  exact mem_filter.mpr ⟨mem_univ _,h.nested i j hij _ (mem_filter.mp he).2⟩

lemma tails (i) (b : ℕ) : Tendsto (fun n =>
    prob (tagWeight (w n)) (fun x : Tags Ω n => b ≤ counts D (seen cut x) i))
    atTop (𝓝 (tail (intensity (D i) (t i)) b)) := by
  apply (Window.supply (h.valid i) (h.positive i) (h.window i) b).congr'
  filter_upwards with n
  exact (tag_marginal (w n) cut i (h.mass n) (hubs (n := n) (D i) b)).symm

lemma old_tails (i) (b : ℕ) : Tendsto (fun n =>
    prob (tagWeight (w (n+1))) (fun x : Tags Ω n => b ≤ counts D (seen cut x) i))
    atTop (𝓝 (tail (intensity (D i) (t i)) b)) := by
  apply (Window.supply (h.valid i) (h.positive i)
    (Window.shift (h.valid i) (h.window i)) b).congr'
  filter_upwards with n
  exact (tag_marginal (w (n+1)) cut i (h.mass _) (hubs (n := n) (D i) b)).symm

lemma deletion (E : (Fin (m+1) → ℕ) → Prop) : Tendsto (fun n =>
    prob (tagWeight (w (n+1))) (fun x : Tags Ω n => E (counts D (seen cut x))) -
    prob (tagWeight (w (n+1))) (fun x : Tags Ω (n+1) => E (counts D (seen cut x))))
    atTop (𝓝 0) := by
  let old (n : ℕ) (x : Tags Ω (n+1)) := counts D (seen cut (restrictTags x))
  let full (n : ℕ) (x : Tags Ω (n+1)) := counts D (seen cut x)
  have hg := ordered_agreement (Ω := fun n => Tags Ω (n+1))
    (w := fun n => tagWeight (w (n+1))) (fun n => h.nonneg _) old full
    (fun _ x => tag_le cut D x) (fun i => intensity (D i) (t i))
    (fun i b => (h.old_tails i b).congr' (Eventually.of_forall fun n =>
      (tag_deletion (w (n+1)) (h.mass _) (fun x : Tags Ω n =>
        b ≤ counts D (seen cut x) i)).symm))
    (fun i b => (h.tails i b).comp (tendsto_add_atTop_nat 1))
  apply (event_gap (fun n => h.nonneg _) hg E).congr'
  filter_upwards with n
  rw [← tag_deletion (w (n+1)) (h.mass _) (fun x : Tags Ω n => E (counts D (seen cut x)))]

lemma regular (j : Fin (m+1)) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => prob (tagWeight (w (n+1))) (fun x : Tags Ω n =>
      ¬ Regular D t j ε (seen cut x))) atTop (𝓝 0) := by
  let bad (i : Fin (m+1)) (n : ℕ) (x : Tags Ω n) :=
    ¬ Nice n (D j) (D (min i j)) (t (min i j)) ε (seen cut x (min i j))
  have hr (i : Fin (m+1)) :
      Tendsto (fun n => prob (tagWeight (w (n+1))) (bad i n)) atTop (𝓝 0) := by
    have hd := h.valid (min i j)
    apply (Window.nice hd (h.order (min_le_right i j)) (h.positive _)
      (Window.shift hd (h.window _)) ε he).congr'
    filter_upwards with n
    exact (tag_marginal (w (n+1)) cut (min i j) (h.mass _) (fun S =>
      ¬ Nice n (D j) (D (min i j)) (t (min i j)) ε S)).symm
  apply (rare_union _ (fun n => h.nonneg (n+1)) bad hr).congr'
  filter_upwards with n
  simp only [Regular,not_forall,bad]

end Experiment

end Arrival
end CliqueSubdivisions
