module

public import MayerRatios.ConcaveDefs

@[expose] public section

namespace MayerRatios.Concave.Split

open Filter Topology Finset
open scoped Classical
noncomputable section

variable {n i j k l r : ℕ} {w : ℕ → ℝ}

lemma before (hw : Weights n w) (hi : 0 < w i) : i < n := by
  exact lt_of_not_ge fun h => hi.ne' (hw.tail i h)

/-- A positive pair of endpoints forces every intermediate weight to be positive. -/
lemma between (hw : Weights n w) (hi : 0 < w i) (hj : 0 < w j)
    (hik : i ≤ k) (hkj : k ≤ j) : 0 < w k := by
  induction k,hik using Nat.le_induction with
  | base => exact hi
  | succ k hk ih =>
    have hp := mul_pos (ih (by omega)) hj
    obtain _ | j := j
    · omega
    exact pos_of_mul_pos_left (hp.trans_le (hw.pair k j (by omega))) (hw.pos j)

lemma endpoints (hw : Weights n w) (h : ¬Block n w) :
    ∃ l r : ℕ, l ≤ r ∧ r < n ∧ ∀ i, 0 < w i ↔ l ≤ i ∧ i ≤ r := by
  let s := (range n).filter fun i => 0 < w i
  have he (i : ℕ) : i ∈ s ↔ 0 < w i := by
    rw [show s = _ by rfl,mem_filter]
    exact ⟨And.right,fun hi => ⟨mem_range.mpr (before hw hi),hi⟩⟩
  have hs : s.Nonempty := by
    by_contra hn
    apply h
    refine ⟨0,0,by omega,0,1,le_rfl,one_pos,fun i => ?_⟩
    have hi : w i = 0 := le_antisymm (le_of_not_gt fun hp => hn ⟨i,(he i).mpr hp⟩) (hw.pos i)
    simp [hi]
  have hl := s.min'_mem hs
  have hr := s.max'_mem hs
  have h₁ := (he _).mp hl
  have h₂ := (he _).mp hr
  refine ⟨_,_,s.min'_le _ hr,before hw h₂,fun i => ⟨fun hi => ?_,fun hi => ?_⟩⟩
  · exact ⟨s.min'_le _ ((he i).mpr hi),s.le_max' _ ((he i).mpr hi)⟩
  exact between hw h₁ h₂ hi.1 hi.2

/-- A strict decrease of the ratio across the middle label. -/
structure Turn (w : ℕ → ℝ) (k : ℕ) : Prop where
  left : 0 < w k
  mid : 0 < w (k+1)
  right : 0 < w (k+2)
  strict : w k * w (k+2) < w (k+1)*w (k+1)

lemma ratio (hw : Weights n w) (hi : 0 < w i) (hj : 0 < w j) (hij : i ≤ j) :
    w (j+1)/w j ≤ w (i+1)/w i := by
  rw [div_le_div_iff₀ hj hi,mul_comm]
  exact hw.pair i j hij

lemma crosses (hw : Weights n w) (hk : Turn w k) (hi : 0 < w i) (hj : 0 < w (j+1))
    (hil : i ≤ k) (hjr : k+1 ≤ j) :
    w i * w (j+1) < w (i+1)*w j := by
  have hp := between hw hk.mid hj hjr j.le_succ
  have ht : w (k+2)/w (k+1) < w (k+1)/w k := by
    rw [div_lt_div_iff₀ hk.mid hk.left,mul_comm]
    exact hk.strict
  rw [mul_comm,← div_lt_div_iff₀ hp hi]
  exact (ratio hw hk.mid hp hjr).trans_lt (ht.trans_le (ratio hw hi hk.left hil))

private lemma common_ratio (hw : Weights n w)
    (hr : ∀ i, 0 < w i ↔ l ≤ i ∧ i ≤ r) (ht : ¬∃ k, Turn w k) :
    ∃ q : ℝ, 0 < q ∧ ∀ i, l ≤ i → i+1 ≤ r → w (i+1) = w i*q := by
  by_cases h : l+1 ≤ r
  · have hl := (hr l).mpr ⟨le_rfl,by omega⟩
    have hl' := (hr (l+1)).mpr ⟨l.le_succ,h⟩
    refine ⟨_,div_pos hl' hl,fun i hi => ?_⟩
    induction i,hi using Nat.le_induction with
    | base => exact fun _ => (mul_div_cancel₀ _ hl.ne').symm
    | succ i hi ih =>
      intro hj
      have h₀ := (hr i).mpr ⟨hi,by omega⟩
      have h₁ := (hr (i+1)).mpr ⟨by omega,by omega⟩
      have h₂ := (hr (i+2)).mpr ⟨by omega,hj⟩
      have he := (hw.pair i (i+1) i.le_succ).eq_of_not_lt
        (fun hs => ht ⟨i,h₀,h₁,h₂,hs⟩)
      apply mul_left_cancel₀ h₀.ne'
      rw [he,← mul_assoc,mul_comm (w i),mul_assoc,← ih (by omega)]
  exact ⟨1,one_pos,fun i hi hj => by omega⟩

lemma turn (hw : Weights n w) (h : ¬Block n w) : ∃ k, Turn w k := by
  obtain ⟨l,r,hl,hr,he⟩ := endpoints hw h
  by_contra hn
  obtain ⟨q,hq,hstep⟩ := common_ratio hw he hn
  have hg (i : ℕ) (hi : l ≤ i) (hj : i ≤ r) : w i = w l * q^(i-l) := by
    induction i,hi using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      rw [hstep i hi hj,ih (by omega),show i+1-l = i-l+1 by omega,pow_succ,mul_assoc]
  apply h
  refine ⟨l,r+1-l,by omega,w l,q,hw.pos _,hq,fun i => ?_⟩
  split
  · rename_i hi
    exact hg i hi.1 (by omega)
  · rename_i hi
    exact le_antisymm (le_of_not_gt fun hp => hi (by have := (he i).mp hp; omega)) (hw.pos _)

end
end MayerRatios.Concave.Split
