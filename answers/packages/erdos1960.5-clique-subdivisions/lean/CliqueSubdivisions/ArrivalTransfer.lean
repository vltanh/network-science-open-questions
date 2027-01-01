module

public import CliqueSubdivisions.ArrivalCompare
public import CliqueSubdivisions.ArrivalOrder
public import CliqueSubdivisions.ArrivalWindow

@[expose] public section

namespace CliqueSubdivisions.Arrival

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

variable {Ω : Type} [Fintype Ω] {m : ℕ}

private theorem random_clock (D : ℕ) (t : ℝ) (hD : 4 ≤ D)
    (w : ℕ → Ω → ℝ) (cut : Fin (m+1) → Ω → Prop)
    (hw : ∀ n, ∑ a, w n a = 1) (i : Fin (m+1))
    (hwin : Window D t (fun n => prob (w n) (cut i)))
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => prob (Transfer.coupled (w n)) (fun y : Tags Ω n × Ordering n =>
      δ ≤ |rescaled n D (seen cut y.1 i).card - t|)) atTop (𝓝 0) := by
  let p n := prob (w n) (cut i)
  have he := (independent_concentration D hD p t hwin.2).div_const (δ^2)
  rw [zero_div] at he
  have hp (n : ℕ) (S : EdgeSet n) : 0 ≤ independent (p n) S :=
    independent_nonneg (hwin.1 n).1 (hwin.1 n).2 S
  have hq (n : ℕ) : prob (Transfer.coupled (w n)) (fun y : Tags Ω n × Ordering n =>
      δ ≤ |rescaled n D (seen cut y.1 i).card - t|) = prob (independent (p n))
        (fun S : EdgeSet n => δ ≤ |rescaled n D S.card - t|) :=
    (Transfer.marginal_tags (w n)
      (fun x : Tags Ω n => δ ≤ |rescaled n D (seen cut x i).card - t|)).trans
      (tag_marginal (w n) cut i (hw n) (fun S => δ ≤ |rescaled n D S.card - t|))
  refine squeeze_zero' ?_ ?_ he
  · exact Eventually.of_forall fun n => by
      rw [hq]
      exact prob_nonneg (hp n) _
  exact Eventually.of_forall fun n => by
    rw [hq]
    exact prob_sq_bound (hp n) (fun S => rescaled n D S.card - t) hδ

theorem tag_transfer (D : Fin (m+1) → ℕ) (t : Fin (m+1) → ℝ)
    (hD : ∀ i, 4 ≤ D i) (ht : ∀ i, 0 < t i)
    (w : ℕ → Ω → ℝ) (cut : Fin (m+1) → Ω → Prop)
    (hw : ∀ n, ∑ a, w n a = 1) (hp : ∀ n a, 0 ≤ w n a)
    (hc : ∀ i j, i ≤ j → ∀ a, cut i a → cut j a)
    (hwin : ∀ i, Window (D i) (t i) (fun n => prob (w n) (cut i)))
    (M : ℕ → Fin (m+1) → ℕ)
    (hM : ∀ i, Tendsto (fun n => rescaled n (D i) (M n i)) atTop (𝓝 (t i)))
    (E : (Fin (m+1) → ℕ) → Prop) :
    Tendsto (fun n =>
      prob uniformOrder (fun π : Ordering n => E (counts D (fun i => reveal π (M n i)))) -
      prob (tagWeight (w n)) (fun x : Tags Ω n => E (counts D (seen cut x))))
      atTop (𝓝 0) := by
  let W (n : ℕ) : Tags Ω n × Ordering n → ℝ := Transfer.coupled (w n)
  let X (n : ℕ) (y : Tags Ω n × Ordering n) := counts D (fun i => reveal y.2 (M n i))
  let Z (n : ℕ) (y : Tags Ω n × Ordering n) :=
    counts D (fun i => reveal y.2 (seen cut y.1 i).card)
  have hw' : ∀ n y, 0 ≤ W n y := fun n => Transfer.nonneg (hp n)
  have he : ∀ i, Tendsto (fun n =>
      prob (W n) (fun y => X n y i ≠ Z n y i)) atTop (𝓝 0) := by
    intro i
    exact Transfer.agreement (Y := fun n => Tags Ω n × Ordering n) (w := W)
      (D := D i) (x := t i) (M := fun n => M n i) (π := fun _ y => y.2)
      (R := fun _ y => (seen cut y.1 i).card) hw'
      (fun n => Transfer.marginal_order (w n) (hw n)) (hD i) (ht i) (hM i)
      (random_clock _ _ (hD i) w cut hw i (hwin i))
  apply (Transfer.compare (Y := fun n => Tags Ω n × Ordering n) (w := W) X Z hw' he E).congr
  intro n
  exact congrArg₂ (·-·)
    (Transfer.marginal_order (w n) (hw n)
      (fun π : Ordering n => E (counts D (fun i => reveal π (M n i)))))
    (Transfer.joint (n := n) (w n) cut hc (fun S => E (counts D S)))

end

end CliqueSubdivisions.Arrival
