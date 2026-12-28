module

public import SubsetPaths.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SubsetPaths

private theorem basicProduct {Ω X Y : Type} {σ : Ω → X → Y} {f g : Ω → ℝ}
    {I : Finset X} {e : ℕ} {c : ℝ} (hf : Reads σ I f) (hg : Cost σ e c g) :
    Cost σ (I.card+e) c (fun w => f w * g w) := by
  induction hg with
  | @basic J g h =>
    have read : Reads σ (I ∪ J) (fun w => f w * g w) := by
      constructor
      · intro w
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hf.1 w)).trans (h.1 w)
      · intro v w hvw
        change f v * g v = f w * g w
        rw [hf.2 v w (fun i hi => hvw i (mem_union_left _ hi)),
          h.2 v w (fun i hi => hvw i (mem_union_right _ hi))]
    exact (Cost.basic read).pad (card_union_le _ _)
  | scale r _ ih =>
    simpa only [mul_left_comm r] using ih.scale r
  | add _ _ ih ik =>
    simpa only [mul_add] using ih.add ik
  | pad _ h ih => exact ih.pad (Nat.add_le_add_left h _)

/-- Local tests multiply by taking unions of coordinates, as in `lem:product`. -/
theorem product {Ω X Y : Type} {σ : Ω → X → Y} {f g : Ω → ℝ}
    {d e : ℕ} {b c : ℝ} (hf : Cost σ d b f) (hg : Cost σ e c g) :
    Cost σ (d+e) (b*c) (fun w => f w * g w) := by
  induction hf with
  | basic h => simpa only [one_mul] using basicProduct h hg
  | scale r _ ih => simpa only [mul_assoc] using ih.scale r
  | add _ _ ih ik => simpa only [add_mul] using ih.add ik
  | pad _ h ih => exact ih.pad (Nat.add_le_add_right h _)

private theorem avgAdd {Ω : Type} [Fintype Ω] (p f g : Ω → ℝ) :
    avg p (fun w => f w + g w) = avg p f + avg p g := by
  simp [avg, mul_add, sum_add_distrib]

private theorem avgScale {Ω : Type} [Fintype Ω] (p f : Ω → ℝ) (r : ℝ) :
    avg p (fun w => r * f w) = r * avg p f := by
  simp only [avg, mul_sum, mul_left_comm r]

/-- Transfer a local mixing estimate by absolute costs in `lem:transfer`. -/
theorem transfer {Ω X Y : Type} [Fintype Ω] {σ : Ω → X → Y} {p q : Ω → ℝ}
    {s d : ℕ} {ε b : ℝ} {f : Ω → ℝ}
    (hm : Mix σ p q s ε) (hf : Cost σ d b f) (hd : d ≤ s) :
    |avg q f - avg p f| ≤ b * ε := by
  induction hf with
  | basic h => simpa only [one_mul] using hm _ hd _ h
  | scale r _ ih =>
    rw [avgScale, avgScale, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih hd) (abs_nonneg _)
  | @add d b c f g _ _ ih ik =>
    rw [avgAdd, avgAdd, add_mul, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (ih hd) (ik hd))
  | pad _ h ih => exact ih (h.trans hd)

private theorem constant {Ω X Y : Type} (σ : Ω → X → Y) :
    Cost σ 0 1 (fun _ => 1) := by
  have hr : Reads σ ∅ (fun _ => 1) := ⟨by simp, fun _ _ _ => rfl⟩
  exact Cost.basic hr

private theorem power {Ω X Y : Type} {σ : Ω → X → Y} {f : Ω → ℝ} {c : ℝ}
    (h : Cost σ 2 c f) (n : ℕ) : Cost σ (2*n) (c^n) (fun w => f w ^ n) := by
  induction n with
  | zero => simpa using constant σ
  | succ n ih => simpa only [pow_succ, Nat.mul_succ] using product ih h

private theorem geometric {Ω X Y : Type} {σ : Ω → X → Y} {f : Ω → ℝ} {c : ℝ}
    (h : Cost σ 2 c f) (n : ℕ) :
    Cost σ (2*n) (∑ i ∈ range n, c^i) (fun w => ∑ i ∈ range n, f w ^ i) := by
  induction n with
  | zero => simpa using (constant σ).scale 0
  | succ n ih =>
    simp only [sum_range_succ]
    exact (ih.add (power h n)).pad (by omega)

/-- The finite comparison by even powers and a geometric sum in `thm:comparison`. -/
theorem comparison {Ω X Y : Type} [Fintype Ω] {σ : Ω → X → Y}
    {p q D J M x : Ω → ℝ} {t : ℕ} {a b c m ε : ℝ}
    (hm : 0 < m) (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 ≤ q w)
    (hj : ∀ w, 0 ≤ J w ∧ J w ≤ 1) (hM : ∀ w, 2 ≤ M w)
    (hx : ∀ w, x w = 1 - 4 * M w / m)
    (hd : Cost σ 4 a D) (hJ : Cost σ 4 b J) (hX : Cost σ 2 c x)
    (hmix : Mix σ p q (4*t+4) ε) :
    |avg q (score D J M) - avg p (score D J M)| ≤
      (a + 8/m * (b * ∑ i ∈ range (2*t), c^i) + c^(2*t)) * ε +
      avg p (fun w => (x w)^(2*t)) := by
  let powerTerm w := (x w)^(2*t)
  let poly w := D w + 8/m * (J w * ∑ i ∈ range (2*t), (x w)^i)
  let rem w := 2 * J w / M w * powerTerm w
  have hpoly : Cost σ (4*t+4) (a + 8/m * (b * ∑ i ∈ range (2*t), c^i)) poly := by
    apply (hd.pad (show 4 ≤ 4*t+4 by omega)).add
    have r := ((product hJ (geometric hX (2*t))).scale (8/m)).pad
      (show 4+2*(2*t) ≤ 4*t+4 by omega)
    rwa [abs_of_pos (by positivity : 0 < 8/m)] at r
  have hpow : Cost σ (4*t+4) (c^(2*t)) powerTerm :=
    (power hX (2*t)).pad (by omega)
  have expansion : score D J M = fun w => poly w + rem w := by
    funext w
    have hpos : 0 < M w := by linarith [hM w]
    have hg := geom_sum_mul_neg (x w) (2*t)
    rw [show 1 - x w = 4 * M w / m by rw [hx w]; ring] at hg
    unfold score poly rem powerTerm
    rw [show (x w)^(2*t) = 1 - (∑ i ∈ range (2*t), (x w)^i) * (4 * M w / m) by
      linarith only [hg]]
    field_simp
    ring
  have hr (r : Ω → ℝ) (hn : ∀ w, 0 ≤ r w) :
      0 ≤ avg r rem ∧ avg r rem ≤ avg r powerTerm := by
    have bounds (w : Ω) : 0 ≤ rem w ∧ rem w ≤ powerTerm w := by
      have hpos : 0 < M w := by linarith [hM w]
      have hnn : 0 ≤ powerTerm w := by
        unfold powerTerm
        rw [mul_comm 2 t, pow_mul]
        exact sq_nonneg _
      have hu : 2 * J w / M w ≤ 1 := by
        rw [div_le_iff₀ hpos]
        linarith [(hj w).2, hM w]
      have hj0 := (hj w).1
      exact ⟨mul_nonneg (by positivity) hnn, mul_le_of_le_one_left hnn hu⟩
    exact ⟨sum_nonneg fun w _ => mul_nonneg (hn w) (bounds w).1,
      sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (bounds w).2 (hn w)⟩
  have hpol := abs_sub_le_iff.mp (transfer hmix hpoly le_rfl)
  have hpower := abs_sub_le_iff.mp (transfer hmix hpow le_rfl)
  rw [expansion, avgAdd q poly rem, avgAdd p poly rem, abs_sub_le_iff]
  constructor <;> linarith [hr p hp, hr q hq]

/-- Propagate conditional errors across a stage as in `lem:propagate`. -/
theorem propagate {Ω : Type} [Fintype Ω] {p D J M f : Ω → ℝ} {y ε δ : ℝ}
    (hp : ∀ w, 0 ≤ p w) (hs : ∑ w, p w = 1) (hd : 0 ≤ δ)
    (hj : ∀ w, 0 ≤ J w ∧ J w ≤ 1)
    (hf : ∀ w, J w ≠ 0 → |f w - 2/M w| ≤ δ)
    (he : |avg p (score D J M) - y| ≤ ε) :
    |avg p (fun w => D w + J w * f w) - y| ≤ δ + ε := by
  apply (abs_sub_le _ (avg p (score D J M)) _).trans
  apply add_le_add _ he
  unfold avg
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ w, p w * δ := by
      refine sum_le_sum fun w _ => ?_
      unfold score
      rw [← mul_sub, abs_mul, abs_of_nonneg (hp w), add_sub_add_left_eq_sub,
        show J w * f w - 2 * J w / M w = J w * (f w - 2/M w) by ring]
      apply mul_le_mul_of_nonneg_left _ (hp w)
      by_cases h : J w = 0
      · simpa [h] using hd
      rw [abs_mul, abs_of_nonneg (hj w).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hj w).2).trans (hf w h)
    _ = δ := by rw [← sum_mul, hs, one_mul]

end SubsetPaths
