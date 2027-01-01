module

public import CliqueSubdivisions.ArrivalRecurrence
public import CliqueSubdivisions.ArrivalTransfer
public import CliqueSubdivisions.TagChoice
public import CliqueSubdivisions.ArrivalTV
public import CliqueSubdivisions.Pivot

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Arrival

variable {m : ℕ}

/-- The whole finite vector of observations converges to the cumulative counts
of independent Poisson increments. See `lem:arrivals`. -/
theorem joint_counts (D : Fin (m+1) → ℕ) (t : Fin (m+1) → ℝ) (h : Schedule D t)
    (M : ℕ → Fin (m+1) → ℕ)
    (hM : ∀ i, Tendsto (fun n => rescaled n (D i) (M n i)) atTop (𝓝 (t i)))
    (E : (Fin (m+1) → ℕ) → Prop) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      E (fun i => supply (host (reveal π (M n i))) (D i)))) atTop
        (𝓝 (arrivalMass D (increments D t) E)) := by
  obtain ⟨w,cut,hw,hp,hc,hwin⟩ := tag_choice D t h
  have he : Experiment D t w cut := ⟨h,hw,hp,hc,hwin⟩
  have ha := (tag_transfer D t h.valid h.positive w cut hw hp hc hwin M hM E).add (he.law E)
  rw [zero_add] at ha
  exact ha.congr fun _ => sub_add_cancel _ _

/-- The count approximation is uniform over events. See `lem:arrivals`. -/
theorem joint_tv (D : Fin (m+1) → ℕ) (t : Fin (m+1) → ℝ) (h : Schedule D t)
    (M : ℕ → Fin (m+1) → ℕ)
    (hM : ∀ i, Tendsto (fun n => rescaled n (D i) (M n i)) atTop (𝓝 (t i)))
    (E : ℕ → (Fin (m+1) → ℕ) → Prop) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      E n (fun i => supply (host (reveal π (M n i))) (D i))) -
        arrivalMass D (increments D t) (E n)) atTop (𝓝 0) :=
  pointwise_tv (Ω := Ordering) D (increments D t) (fun _ => uniformOrder)
    (fun n π i => supply (host (reveal π (M n i))) (D i)) h.nonneg
    (fun _ => uniform_nonneg) (joint_counts D t h M hM) E

/-- The joint distribution of the first subdivision steps, at positive time
coordinates in degree and time order. See `ext:hit`. -/
theorem joint_subdivisions (D : Fin (m+1) → ℕ) (t : Fin (m+1) → ℝ)
    (h : Schedule D t) (u : ℕ → Fin (m+1) → ℝ)
    (hu : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (t i)))
    {v : Fin (m+1) → ℕ} (H : ∀ i, SimpleGraph (Fin (v i)))
    (hH : ∀ i j, 2 ≤ deg (H i) j) (hd : ∀ i j, deg (H i) j ≤ D i)
    (hb : ∀ i, 0 < demand (H i) (D i)) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      ∀ i, byTime (D i) (occurs (H i)) π (u n i))) atTop
        (𝓝 (arrivalMass D (increments D t) (fun z => ∀ i, demand (H i) (D i) ≤ z i))) := by
  let M n i := clockStep n (D i) (u n i)
  let b i := demand (H i) (D i)
  let Good (n : ℕ) (π : Ordering n) := ∀ i, ∃ l,
    arrives (hubs (D i) (b i)) π l ∧ arrives (occurs (H i)) π l
  have hg : Tendsto (fun n => prob uniformOrder (fun π => ¬Good n π)) atTop (𝓝 0) := by
    simp only [prob_not (uniform_sum _)]
    simpa only [sub_self] using (first_family_steps H D hH hd h.valid hb).const_sub 1
  have hc := joint_counts D t h M
    (fun i => clock_limit (D i) (h.valid i) _ _ (hu i)) (fun z => ∀ i, b i ≤ z i)
  have he : ∀ᶠ n in atTop, ∀ π : Ordering n, Good n π → ∀ i,
      (b i ≤ supply (host (reveal π (M n i))) (D i) ↔ byTime (D i) (occurs (H i)) π (u n i)) := by
    have hcl : ∀ᶠ n in atTop, ∀ i, ∀ (π : Ordering n) (P : EdgeSet n → Prop),
        Monotone P → (byTime (D i) P π (u n i) ↔ P (reveal π (M n i))) :=
      eventually_all.mpr fun i => clock_iff _ (h.valid i) _ _ (hu i)
    filter_upwards [hcl] with n hn
    intro π hp i
    obtain ⟨l,hl,ht⟩ := hp i
    refine (hn i π (hubs _ _) (hubs_mono _ _)).symm.trans ?_
    constructor
    · rintro ⟨k,hk,hku⟩
      exact ⟨l,ht,(first_unique hk hl) ▸ hku⟩
    rintro ⟨k,hk,hku⟩
    exact ⟨l,hl,(first_unique hk ht) ▸ hku⟩
  have hl := hc.sub hg
  have hr := hc.add hg
  rw [sub_zero] at hl
  rw [add_zero] at hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr ?_ ?_
  · filter_upwards [he] with n hn
    exact sub_le_iff_le_add.mpr (prob_add uniform_nonneg fun π hp hx hg' =>
      hx (fun i => (hn π hg' i).mp (hp i)))
  filter_upwards [he] with n hn
  exact prob_add uniform_nonneg fun π hp hx hg' => hx (fun i => (hn π hg' i).mpr (hp i))

end Arrival
end CliqueSubdivisions
