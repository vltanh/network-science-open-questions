module

public import MayerRatios.RodsOrientation
public import MayerRatios.RodsPhaseArea

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Phase

/-- The sector condition up to the last site of a prefix. -/
structure Prefix (m n : ℕ) (z : ℂ) (Z : ℕ → ℂ) : Prop where
  ne : ∀ i ≤ n, Z i ≠ 0
  turn : ∀ i j, i ≤ j → j ≤ n → j ≤ i+m+1 → Turn z (Z i) (Z j)

/-- The delayed average determines a sector containing the last window of the prefix. -/
structure Frame (m n : ℕ) (w : ℕ → ℝ) (z : ℂ) (Z : ℕ → ℂ) : Prop extends Prefix m n z Z where
  live : lag m w Z n ≠ 0
  delayed : ∀ i, n-m ≤ i → i ≤ n → Turn z (lag m w Z n) (Z i)

variable {m n : ℕ} {w b : ℕ → ℝ} {z : ℂ} {Z : ℕ → ℂ}

/-- Successive delayed averages belong to the same sector, since their combined
support has width at most one core length. -/
lemma shifted (hw : Concave.Weights (m+1) w) (ht : ∑ i ∈ range (m+1), w i = 1)
    (hz : 0 < z.im) (hp : Prefix m (n+1) z Z) :
    lag m w Z (n+1) ≠ 0 ∧ Turn z (lag m w Z n) (lag m w Z (n+1)) := by
  have ha := hp.ne (n-m-m) (by omega)
  have h₀ : lag m w Z n ≠ 0 ∧ Turn z (Z (n-m-m)) (lag m w Z n) := by
    refine mixture hw ht hz ha fun i hi => ⟨hp.ne _ ?_,hp.turn _ _ ?_ ?_ ?_⟩ <;> omega
  have h₁ : lag m w Z (n+1) ≠ 0 ∧ Turn z (Z (n-m-m)) (lag m w Z (n+1)) := by
    refine mixture hw ht hz ha fun i hi => ⟨hp.ne _ ?_,hp.turn _ _ ?_ ?_ ?_⟩ <;> omega
  refine ⟨h₁.1,within hz ha h₀.1 h₀.2 h₁.2 (orientation hw ?_)⟩
  intro i j hij hj
  exact (hp.turn (n+1-m-j) (n+1-m-i) (by omega) (by omega) (by omega)).1

lemma strengthen (hw : Concave.Weights (m+1) w) (ht : ∑ i ∈ range (m+1), w i = 1)
    (hz : 0 < z.im) (hp : Prefix m (n+1) z Z) (hx : lag m w Z n ≠ 0)
    (ha : ∀ i, n-m ≤ i → i ≤ n+1 → Turn z (lag m w Z n) (Z i)) :
    Frame m (n+1) w z Z := by
  obtain ⟨hl,hs⟩ := shifted hw ht hz hp
  refine ⟨hp,hl,?_⟩
  intro i hi hi'
  have htop : 0 ≤ area (lag m w Z (n+1)) (Z (n+1-m)) := by
    rw [lag_left]
    refine sum_nonneg fun j hj => mul_nonneg (hw.pos j) ?_
    have hj' := mem_range.mp hj
    exact (hp.turn (n+1-m-j) (n+1-m) (by omega) (by omega) (by omega)).1
  have ht' := ha i (by omega) hi'
  refine within hz hx hl hs ht' ?_
  exact transitive hz hx (hp.ne (n+1-m) (by omega)) hs
    (ha _ (by omega) (by omega)) ht' htop (hp.turn _ _ hi hi' (by omega)).1

lemma extend (hw : Concave.Weights (m+1) w) (ht : ∑ i ∈ range (m+1), w i = 1)
    (hb : ∀ i, 0 ≤ b i) (hz : 0 < z.im) (he : Evolution m w b z Z)
    (h : Frame m n w z Z) : Frame m (n+1) w z Z := by
  have hs : Z (n+1) ≠ 0 ∧ Turn z (lag m w Z n) (Z (n+1)) := by
    rw [he.step]
    exact advance hz (hb n) h.live (h.ne n le_rfl) (h.delayed n (by omega) le_rfl)
  have hp : Prefix m (n+1) z Z := by
    constructor
    · intro i hi
      rcases hi.eq_or_lt with rfl | hi'
      · exact hs.1
      · exact h.ne i (by omega)
    intro i j hij hj hj'
    rcases hj.eq_or_lt with rfl | hj
    · rcases hij.eq_or_lt with rfl | hi
      · exact refl hz hs.1
      rw [he.step]
      exact advance_from (hb n) (h.delayed i (by omega) (by omega))
        (h.turn i n (by omega) le_rfl (by omega))
    exact h.turn i j hij (by omega) hj'
  refine strengthen hw ht hz hp h.live ?_
  intro i hi hi'
  rcases hi'.eq_or_lt with rfl | hi'
  · exact hs.2
  exact h.delayed i hi (by omega)

lemma frame (hw : Concave.Weights (m+1) w) (ht : ∑ i ∈ range (m+1), w i = 1)
    (hb : ∀ i, 0 ≤ b i) (hz : 0 < z.im) (he : Evolution m w b z Z) (n : ℕ) :
    Frame m n w z Z := by
  induction n with
  | zero =>
    have hn : Z 0 ≠ 0 := he.start.trans_ne one_ne_zero
    have hl : lag m w Z 0 = Z 0 := by
      simp only [lag,Nat.zero_sub,← sum_mul,← Complex.ofReal_sum,ht,Complex.ofReal_one,
        one_mul]
    refine ⟨⟨?_,?_⟩,hl.trans_ne hn,?_⟩
    · intro i hi
      exact (show i = 0 by omega) ▸ hn
    · intro i j hij hj _
      rw [show i = 0 by omega,show j = 0 by omega]
      exact refl hz hn
    · intro i _ hi
      rw [hl,show i = 0 by omega]
      exact refl hz hn
  | succ n h => exact extend hw ht hb hz he h

end Phase

/-- The phase of the partition function advances by at most arg z over one core length. -/
theorem positivePhase {m : ℕ} {w b : ℕ → ℝ} {z : ℂ} {Z : ℕ → ℂ}
    (hw : Concave.Weights (m+1) w) (ht : ∑ i ∈ range (m+1), w i = 1)
    (hb : ∀ i, 0 ≤ b i) (hz : 0 < z.im) (he : Evolution m w b z Z) :
    (∀ n, Z n ≠ 0) ∧ (∀ i j, i ≤ j → j ≤ i+m+1 → Turn z (Z i) (Z j)) := by
  have h := Phase.frame hw ht hb hz he
  exact ⟨fun n => (h n).ne n le_rfl, fun i j hij hj => (h j).turn i j hij le_rfl hj⟩

end
end MayerRatios.Rods
