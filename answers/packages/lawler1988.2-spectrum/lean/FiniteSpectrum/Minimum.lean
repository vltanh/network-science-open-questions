module

public import FiniteSpectrum.Uniform

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiniteSpectrum

variable {d l : ℕ} {r : ℝ}

lemma pathLoss (f : ℕ → ℝ) (m : ℕ) (hb : ∀ i ≤ m, 0 ≤ f i ∧ f i ≤ 1)
    (u : ℕ) (hu : u < m) (he : f u = 1) :
    1 - f m ≤ ∑ i ∈ range m, f i * (1 - f (i+1)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [sum_range_succ]
    by_cases h : u = m
    · subst u
      rw [he,one_mul]
      exact le_add_of_nonneg_left (sum_nonneg fun i hi => by
        have h := mem_range.mp hi
        exact mul_nonneg (hb i (by omega)).1 (sub_nonneg.mpr (hb (i+1) (by omega)).2))
    · have H := ih (fun i hi => hb i (by omega)) (by omega)
      linarith only [H,mul_nonneg (sub_nonneg.mpr (hb m (by omega)).2)
        (hb (m+1) (by omega)).1]

lemma sinkCount {g : Sites d l → ℝ} (hg : Binary g) (j : Fin l) (hj : g (.inr j) = 0) :
    0 ≤ ∑ z, g (.inr z) ∧ (∑ z, g (.inr z)) ≤ (l:ℝ)-1 := by
  constructor
  · exact sum_nonneg (fun z _ => by rcases hg (.inr z) with h|h <;> simp [h])
  · have h (z : Fin l) : g (.inr z) ≤ 1 - (if z=j then 1 else 0) := by
      by_cases hz : z = j
      · simp [hz,hj]
      · rcases hg (.inr z) with h|h <;> simp [hz,h]
    simpa [sum_sub_distrib] using sum_le_sum (s := univ) (fun z _ => h z)

lemma tickSum (hl : 0 < l) {g : Sites d l → ℝ} (hg : Binary g)
    (i : Fin d) (j : Fin l) (hi : g (.inl i) = 1) (hj : g (.inr j) = 0) :
    1 ≤ ∑ x, g x * (1 - tick g x) := by
  have h (t : ℕ) (_ : t ≤ d) : 0 ≤ read g t ∧ read g t ≤ 1 := by
    constructor
    · rw [← read_const (d := d) hl 0 t]
      exact read_le (fun z => by rcases hg z with h|h <;> simp [h]) t
    · rw [← read_const (d := d) hl 1 t]
      exact read_le (fun z => by rcases hg z with h|h <;> simp [h]) t
  have he := pathLoss (read g) d h i i.isLt (by simpa [read] using hi)
  rw [← Fin.sum_univ_eq_sum_range,show read g d = sink g by simp [read]] at he
  have hh : 1 - sink g ≤ ∑ t, g (.inl t) * (1 - tick g (.inl t)) := by
    simpa only [tick,read,Fin.isLt, dite_true, Fin.eta] using he
  rw [Fintype.sum_sum_type]
  refine le_trans ?_ (add_le_add_left hh _)
  simp only [tick,← sum_mul]
  obtain ⟨hb,hc⟩ := sinkCount hg j hj
  unfold sink
  field_simp
  nlinarith

lemma selected (hd : 0 < d) (hl : 0 < l)
    {g : Sites d l → ℝ} (hg : Binary g)
    (i : Fin d) (j : Fin l) (hi : g (.inl i) = 1) (hj : g (.inr j) = 0) :
    ratio l / ((d : ℝ) + l) ≤ energy clock uniform g g := by
  have hr : 0 < ratio l := by unfold ratio; positivity
  have hu : 0 ≤ 1-ratio l := by
    apply sub_nonneg.mpr
    exact (div_le_one (by positivity : 0 < (l:ℝ)+1)).mpr (by linarith)
  have hm (x : Sites d l) : g x ≤ 1 := by rcases hg x with h|h <;> simp [h]
  have ha : read g 0 ≤ 1 := by
    rw [← read_const (d := d) hl 1 0]
    exact read_le hm _
  have hb : ∑ k, g (.inl k) ≤ (d:ℝ) := by
    simpa using sum_le_sum (s := univ) (fun k _ => hm (.inl k))
  have hc : (ratio l * read g 0 + (1 - ratio l) * ∑ k, g (.inl k)) /
      ((d : ℝ) + l) ≤ 1-ratio l := by
    refine le_trans
      (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left ha hr.le)
        (mul_le_mul_of_nonneg_left hb hu)) (by positivity)) ?_
    unfold ratio
    field_simp
    linarith
  let z := (d : ℝ) + l
  have hz : 0 < z := by dsimp [z]; positivity
  calc
    _ = (1 / z) * ratio l * 1 := by ring
    _ ≤ (1 / z) * ratio l * ∑ x, g x * (1 - tick g x) :=
      mul_le_mul_of_nonneg_left (tickSum hl hg i j hi hj) (by positivity)
    _ ≤ _ := by
      rw [mul_sum,energy]
      apply sum_le_sum
      intro x _
      rw [uniform, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases hg x with hx|hx
      · simp [hx]
      · simp only [hx,one_mul,clock,step]
        linarith

lemma reverseCut {X : Type} [Fintype X] {P : Kernel X} {μ g : X → ℝ}
    (hp : Stationary P μ) :
    energy P μ (fun x => 1 - g x) (fun x => 1 - g x) = energy P μ g g := by
  have he (x : X) : P (fun y => 1 - g y) x = 1 - P g x := by
    have h := hp.add (fun _ => 1) (fun y => -1*g y) x
    rw [hp.one,hp.mul] at h
    simpa only [neg_one_mul,sub_eq_add_neg] using h
  have hf (x : X) : (1-g x) * (1-g x - (1 - P g x)) =
      g x * (g x - P g x) + (P g x - g x) := by ring
  have hz : (∑ x, μ x * (P g x - g x)) = 0 := by
    simp only [mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr (hp.inv g)
  unfold energy
  simp only [he,hf,mul_add,sum_add_distrib,hz,add_zero]

/-- Bound every nontrivial cut of the uniform clock. `thm:floor` -/
theorem clockMinimum {d l : ℕ} (hd : 0 < d) (hl : 0 < l)
    {g : Sites d l → ℝ} (hg : Binary g) (hn : ∃ x y, g x ≠ g y) :
    ratio l / ((d : ℝ) + l) ≤ energy clock uniform g g := by
  have hs : ∃ (i : Fin d) (j : Fin l), g (.inl i) ≠ g (.inr j) := by
    by_contra! he
    obtain ⟨x,y,hxy⟩ := hn
    have h (z : Sites d l) : g z = g (.inl ⟨0,hd⟩) := by
      cases z with
      | inl i => exact (he i ⟨0,hl⟩).trans (he ⟨0,hd⟩ ⟨0,hl⟩).symm
      | inr j => exact (he ⟨0,hd⟩ j).symm
    exact hxy ((h x).trans (h y).symm)
  obtain ⟨i,j,hij⟩ := hs
  rcases hg (.inl i) with hi|hi
  · have hj := (hg (.inr j)).resolve_left (fun h => hij (hi.trans h.symm))
    rw [← reverseCut (clockStationary hd hl)]
    apply selected hd hl _ i j (by simp [hi]) (by simp [hj])
    intro x
    rcases hg x with h|h <;> simp [h]
  · exact selected hd hl hg i j hi ((hg (.inr j)).resolve_right
      (fun h => hij (hi.trans h.symm)))

lemma maxSpread (hd : 0 < d) (h₁ : d ≤ l) (h₂ : l ≤ d+1)
    {g : Sites d l → ℝ} (hg : Binary g) :
    spread uniform g ≤ ((d : ℝ) / ((d:ℝ)+l)) * (1 - (d : ℝ) / ((d:ℝ)+l)) := by
  let s := (univ.filter (fun x => g x = 1)).card
  have h : ∑ x, g x = (s:ℝ) := by
    calc
      _ = ∑ x, if g x = 1 then (1:ℝ) else 0 :=
        sum_congr rfl fun x _ => by rcases hg x with h|h <;> simp [h]
      _ = _ := by rw [← sum_filter]; simp [s]
  have he : avg uniform g = (s:ℝ) / ((d:ℝ)+l) := by
    simp only [avg,uniform,← mul_sum,h]
    rw [one_div,inv_mul_eq_div]
  have hf : ((s:ℝ)-d)*((s:ℝ)-l) ≥ 0 := by
    by_cases ha : s ≤ d
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (by exact_mod_cast ha))
        (sub_nonpos.mpr (by exact_mod_cast ha.trans h₁))
    · have hb : l ≤ s := by omega
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h₁.trans hb))
        (sub_nonneg.mpr (by exact_mod_cast hb))
  rw [spread,he]
  field_simp
  linarith

/-- Compute the exact conductance of the balanced uniform clock. `thm:exact` -/
theorem clockExact {d l : ℕ} (hd : 0 < d) (h₁ : d ≤ l) (h₂ : l ≤ d+1) :
    exactCut (clock (d := d) (l := l)) uniform
      (((d : ℝ) + l) / ((d : ℝ) * (l+1))) := by
  have hl := hd.trans_le h₁
  have hp := clockStationary hd hl
  obtain ⟨hm,he⟩ := clockCut hd hl
  have hz : (((d:ℝ)+l) / ((d:ℝ)*(l+1))) *
      ((d / ((d:ℝ)+l)) * (1 - d / ((d:ℝ)+l))) = ratio l / ((d:ℝ)+l) := by
    unfold ratio
    field_simp
    ring
  constructor
  · intro g hg
    by_cases h : ∃ x y, g x ≠ g y
    · exact le_trans (mul_le_mul_of_nonneg_left (maxSpread hd h₁ h₂ hg)
        (by positivity)) (hz.le.trans (clockMinimum hd hl hg h))
    · push Not at h
      let i : Sites d l := .inl ⟨0,hd⟩
      have h₀ : avg uniform g = g i := by
        rw [show g = (fun _ => g i) from funext fun x => h x i]
        rw [avg, ← sum_mul,uniformMass hd,one_mul]
      rw [spread,h₀]
      have hu : g i * (1 - g i) = 0 := by rcases hg i with t|t <;> simp [t]
      rw [hu,mul_zero]
      exact hp.flow hg
  · refine ⟨initial,?_,?_,?_⟩
    · rintro (i|i) <;> simp [initial]
    · rw [spread,hm]
      exact mul_pos (by positivity) (sub_pos.mpr
        ((div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (by positivity))))
    · rwa [spread,hm,he]

end FiniteSpectrum
