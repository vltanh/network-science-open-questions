module

public import MatchingRatio.Spacing

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] [Fintype V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

open Real

variable {I : Type*} [Fintype I] {idx : V → I} {w : I → ℝ} {L : ℝ}

theorem Model.band_peak (h : Model G b K) (o : Bands G b idx w L)
    (top : ∀ x, height G b x ≤ C G b u z) :
    C G b u z ≤ (scale G K * L^2) ^ Linear.degree (Fintype.card I) := by
  have mp := (h.h_pos u).trans_le (top u)
  have ne : u ≠ z := by
    rintro rfl
    rw [h.diag] at mp
    exact lt_irrefl _ mp
  have wp (i : I) : w i ≤ C G b u z := by
    obtain ⟨x,rfl'⟩ := o.attain i
    rw [rfl']
    exact top x
  have hu := le_antisymm (wp (idx u)) ((C_le G b u z).trans (o.range u).1)
  have hz := le_antisymm (wp (idx z)) ((le_C G b u z).trans (o.range z).1)
  have scaleP := zero_lt_one.trans (h.scale_gt u)
  have b' : scale G K ≤ scale G K * L^2 :=
    le_mul_of_one_le_right scaleP.le (one_le_pow₀ o.one)
  let δ := log (scale G K * L^2)
  have lp : 0 ≤ δ := log_nonneg ((h.scale_gt u).le.trans b')
  have box (i : I) : -δ ≤ log (w i) ∧ log (w i) ≤ log (w (idx u)) := by
    obtain ⟨x,eq⟩ := o.attain i
    have xp := h.h_pos x
    have a := log_le_log zero_lt_one (h.height_lower x)
    rw [log_one,log_mul xp.ne' scaleP.ne'] at a
    rw [hu,eq]
    exact ⟨by unfold δ; linarith [log_le_log scaleP b'],log_le_log xp (top x)⟩
  by_contra! big
  have gt := log_lt_log (pow_pos (scaleP.trans_le b') _) big
  rw [log_pow,← hu] at gt
  obtain ⟨f,rp,lim,tie,small,large,pairs⟩ := Linear.encode (x := fun i => log (w i))
    (m := idx u) lp gt box
  have sep := bands_of_order h o (mp := mp) lim
    (fun i j k => by rw [← hu]; exact small i j k)
    (fun i j k => by rw [← hu]; exact large i j k) pairs
  exact h.obstruction ne rp top rfl (tie _ (by rw [hz,hu])) sep

theorem Model.band_pair (h : Model G b K) (o : Bands G b idx w L) (v t : V) :
    C G b v t ≤ (scale G K * L^2) ^ Linear.degree (Fintype.card I) := by
  obtain ⟨x,_,mx⟩ := exists_max_image univ (height G b) ⟨v,mem_univ _⟩
  obtain ⟨y,eq⟩ := attain G b x
  have a (p) : height G b p ≤ C G b x y := by rw [eq]; exact mx _ (mem_univ _)
  exact (C_le G b v t).trans ((a _).trans (h.band_peak o a))

theorem Model.pair_bound (h : Model G b K) (v t : V) :
    C G b v t ≤ scale G K ^ Linear.degree #(levels G b) := by
  let H := levels G b
  let g (x : V) : ↥H := ⟨height G b x,mem_levels _ _ _⟩
  have prop : Bands G b g Subtype.val 1 := by
    refine ⟨le_rfl,?_,?_⟩
    · intro i
      obtain ⟨x,_,eq⟩ := mem_image.mp i.prop
      exact ⟨x,eq.symm⟩
    exact fun _ => ⟨le_rfl,by simp [g]⟩
  simpa [H] using h.band_pair prop v t

end MatchingRatio
