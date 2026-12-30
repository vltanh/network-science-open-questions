module

public import MayerRatios.RodsOrientation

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


open Shift

lemma entry {i k : ℕ} (hk : Frame m k w z Z) (hi : i ≤ k) (hl : k ≤ i+m) :
    Turn z (Z i) (z * lag m w Z k) := by
  have h := hk.delayed i (by omega) hi
  refine ⟨h.2,?_⟩
  change 0 ≤ area (z * _) (z * _)
  rw [rotate]
  exact mul_nonneg (Complex.normSq_nonneg z) h.1

lemma turns (hz : 0 < z.im) (hp : ∀ k ≤ n, Frame m k w z Z)
    (ho : ∀ k < n, 0 ≤ area (lag m w Z k) (lag m w Z (k+1)))
    (i j : ℕ) (hi : i ≤ j) (hj : j ≤ n) (hl : j ≤ i+m) :
    0 ≤ area (z * lag m w Z i) (z * lag m w Z j) := by
  induction j,hi using Nat.le_induction with
  | base => rw [diagonal]
  | succ j hij ih =>
    have hn : z ≠ 0 := fun h => hz.ne (by simp [h])
    refine transitive hz ((hp i (by omega)).ne i le_rfl)
      (mul_ne_zero hn (hp j (by omega)).live)
      (entry (hp i (by omega)) le_rfl (by omega))
      (entry (hp j (by omega)) hij (by omega))
      (entry (hp _ hj) (by omega) hl) (ih (by omega) (by omega)) ?_
    rw [rotate]
    exact mul_nonneg (Complex.normSq_nonneg z) (ho j (by omega))

lemma realLeft (s : ℝ) (x y : ℂ) : area (s*x) y = s * area x y := by
  simp [coords,Complex.mul_re,Complex.mul_im]
  ring

lemma realRight (s : ℝ) (x y : ℂ) : area x (s*y) = s * area x y := by
  rw [swap,realLeft,swap y,mul_neg,neg_neg]

/-- A nonzero increment is a nonnegative multiple of a rotated earlier average. -/
lemma entry_step (he : Evolution m w b z Z) (i : ℕ) (hi : i ≤ m) :
    step m n Z i = 0 ∨ step m n Z i = (b (n-m-i) : ℂ) * (z * lag m w Z (n-m-i)) := by
  rw [step,ite_eq_left hi]
  by_cases hk : n < m+i
  · exact Or.inl (by rw [show n+1-m-i = n-m-i by omega,sub_self])
  right
  rw [show n+1-m-i = n-m-i+1 by omega,he.step,add_sub_cancel_left]

lemma stepOrder (hb : ∀ i, 0 ≤ b i) (hz : 0 < z.im) (he : Evolution m w b z Z)
    (hp : ∀ k ≤ n, Frame m k w z Z)
    (ho : ∀ k < n, 0 ≤ area (lag m w Z k) (lag m w Z (k+1)))
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ m+1) :
    0 ≤ area (step m n Z j) (step m n Z i) := by
  rcases hij.eq_or_lt with rfl|h
  · rw [diagonal]
  rcases entry_step (n := n) he i (by omega) with hi|hi
  · simp [hi,area]
  rw [hi, realRight]
  apply mul_nonneg (hb _)
  rcases hj.eq_or_lt with rfl|hj'
  · rw [step,ite_eq_right (by omega),show n+1-m-(m+1) = n-m-m by omega]
    exact ((hp (n-m-i) (by omega)).delayed (n-m-m) (by omega) (by omega)).2
  rcases entry_step (n := n) he j (by omega) with h'|h'
  · simp [h',area]
  rw [h',realLeft]
  exact mul_nonneg (hb _) (turns hz hp ho _ _ (by omega) (by omega) (by omega))

/-- Successive delayed averages belong to the same sector, since their combined
support has width at most one core length. -/
lemma shifted (hw : ∀ i, 0 ≤ w i) (ht : ∑ i ∈ range (m+1), w i = 1)
    (hz : 0 < z.im) (hp : Prefix m (n+1) z Z)
    (hrot : 0 ≤ area (lag m w Z n) (lag m w Z (n+1))) :
    lag m w Z (n+1) ≠ 0 ∧ Turn z (lag m w Z n) (lag m w Z (n+1)) := by
  have ha := hp.ne (n-m-m) (by omega)
  have h₀ : lag m w Z n ≠ 0 ∧ Turn z (Z (n-m-m)) (lag m w Z n) := by
    refine mixture hw ht hz ha fun i hi => ⟨hp.ne _ ?_,hp.turn _ _ ?_ ?_ ?_⟩ <;> omega
  have h₁ : lag m w Z (n+1) ≠ 0 ∧ Turn z (Z (n-m-m)) (lag m w Z (n+1)) := by
    refine mixture hw ht hz ha fun i hi => ⟨hp.ne _ ?_,hp.turn _ _ ?_ ?_ ?_⟩ <;> omega
  exact ⟨h₁.1,within hz ha h₀.1 h₀.2 h₁.2 hrot⟩

lemma strengthen (hw : ∀ i, 0 ≤ w i) (ht : ∑ i ∈ range (m+1), w i = 1)
    (hz : 0 < z.im) (hp : Prefix m (n+1) z Z)
    (hrot : 0 ≤ area (lag m w Z n) (lag m w Z (n+1))) (hx : lag m w Z n ≠ 0)
    (ha : ∀ i, n-m ≤ i → i ≤ n+1 → Turn z (lag m w Z n) (Z i)) :
    Frame m (n+1) w z Z := by
  obtain ⟨hl,hs⟩ := shifted hw ht hz hp hrot
  refine ⟨hp,hl,?_⟩
  intro i hi hi'
  have htop : 0 ≤ area (lag m w Z (n+1)) (Z (n+1-m)) := by
    rw [lag_left]
    refine sum_nonneg fun j hj => mul_nonneg (hw j) ?_
    have hj' := mem_range.mp hj
    exact (hp.turn (n+1-m-j) (n+1-m) (by omega) (by omega) (by omega)).1
  have ht' := ha i (by omega) hi'
  refine within hz hx hl hs ht' ?_
  exact transitive hz hx (hp.ne (n+1-m) (by omega)) hs
    (ha _ (by omega) (by omega)) ht' htop (hp.turn _ _ hi hi' (by omega)).1

lemma extend (hw : ∀ i, 0 ≤ w i) (ht : ∑ i ∈ range (m+1), w i = 1)
    (hb : ∀ i, 0 ≤ b i) (hz : 0 < z.im) (he : Evolution m w b z Z)
    (h : Frame m n w z Z) (hrot : 0 ≤ area (lag m w Z n) (lag m w Z (n+1))) : Frame m (n+1) w z Z := by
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
  refine strengthen hw ht hz hp hrot h.live ?_
  intro i hi hi'
  rcases hi'.eq_or_lt with rfl | hi'
  · exact hs.2
  exact h.delayed i hi (by omega)

lemma frame (hw : ∀ i, 0 ≤ w i) (hc : LogGrid w) (ht : ∑ i ∈ range (m+1), w i = 1)
    (hb : ∀ i, 0 ≤ b i) (hz : 0 < z.im) (he : Evolution m w b z Z) (n : ℕ) :
    (∀ k ≤ n, Frame m k w z Z) ∧
      (∀ k < n, 0 ≤ area (lag m w Z k) (lag m w Z (k+1))) := by
  induction n with
  | zero =>
    refine ⟨?_,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    intro k hk
    rw [Nat.eq_zero_of_le_zero hk]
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
  | succ n ih =>
    have ha := orientedSteps hw hc (stepOrder hb hz he ih.1 ih.2)
    constructor
    · intro k hk
      rcases hk.eq_or_lt with rfl|hh
      · exact extend hw ht hb hz he (ih.1 n le_rfl) ha
      exact ih.1 k (by omega)
    intro k hk
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl|hh
    · exact ha
    exact ih.2 k hh

end Phase

/-- The phase of the partition function advances by at most arg z over one core length. -/
theorem positivePhase {m : ℕ} {w b : ℕ → ℝ} {z : ℂ} {Z : ℕ → ℂ}
    (hw : ∀ i, 0 ≤ w i) (hc : LogGrid w)
    (ht : ∑ i ∈ range (m+1), w i = 1)
    (hb : ∀ i, 0 ≤ b i) (hz : 0 < z.im) (he : Evolution m w b z Z) :
    (∀ n, Z n ≠ 0) ∧ (∀ i j, i ≤ j → j ≤ i+m+1 → Turn z (Z i) (Z j)) := by
  have h (n : ℕ) := (Phase.frame hw hc ht hb hz he n).1 n le_rfl
  exact ⟨fun n => (h n).ne n le_rfl, fun i j hij hj => (h j).turn i j hij le_rfl hj⟩

end
end MayerRatios.Rods
