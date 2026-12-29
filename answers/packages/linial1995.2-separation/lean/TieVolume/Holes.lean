module

public import TieVolume.Estimate

@[expose] public section
open MeasureTheory Finset
open scoped Classical
noncomputable section

namespace TieVolume

variable {d k l : ℕ}

private theorem avoid (G : Fin (d+2) → Coord (d+1) → Prop)
    (hg : prefixGap G) (t : ℝ) (a : Fin d → Fin (d+2)) (n : ℕ) (hn : n ≤ d) :
    ∃ x : Coord (d+1), x 0 = t ∧ ∀ y : Coord (d+1),
      (∀ j : Fin (d+1), j.val ≤ n → y j = x j) →
      ∀ i : Fin d, i.val < n → ¬ G (a i) y := by
  induction n with
  | zero => exact ⟨fun _ => t, rfl, fun _ _ i hi => by omega⟩
  | succ n ih =>
    obtain ⟨x, hx, hu⟩ := ih (by omega)
    let p : Fin d := ⟨n, hn⟩
    obtain ⟨w,hw⟩ := hg p.succ (a p) x
    refine ⟨Function.update x p.succ w, ?_, ?_⟩
    · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, hx]
    intro y hy i hi
    have hv (j : Fin (d+1)) (hj : j.val ≤ n) : y j = x j := by
      have hne : j ≠ p.succ := by simp [p, Fin.ext_iff]; omega
      rw [hy j (by omega), Function.update_of_ne hne]
    by_cases he : i = p
    · rw [he]
      apply hw y
      · intro j hj
        exact hv j (Nat.le_of_lt_succ (show j.val < n+1 from hj))
      · rw [hy p.succ (by simp [p]), Function.update_self]
    · apply hu y hv i
      have : i.val ≠ n := fun e => he (Fin.ext e)
      omega

/-- A first coordinate cannot exclude two colors under the prefix condition. See `lem:holes`. -/
theorem distinctHoles (d : ℕ) (G : Fin (d+2) → Coord (d+1) → Prop)
    (hc : ∀ x, ∃ c, G c x) (hg : prefixGap G)
    (a b : Fin (d+2)) (hne : a ≠ b) (t : ℝ)
    (ha : ∀ x, x 0 = t → ¬ G a x) (hb : ∀ x, x 0 = t → ¬ G b x) : False := by
  obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq hne.symm
  let f := fun i : Fin d => a.succAbove (p.succAbove i)
  obtain ⟨x, hx, hu⟩ := avoid G hg t f d le_rfl
  obtain ⟨c, hc⟩ := hc x
  have hca : c ≠ a := fun e => ha x hx (e ▸ hc)
  have hcb : c ≠ b := fun e => hb x hx (e ▸ hc)
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hca
  have hip : i ≠ p := fun e => hcb (hi.symm.trans ((congrArg a.succAbove e).trans hp))
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hip
  apply hu x (fun _ _ => rfl) j j.isLt
  simpa [f, hj, hi] using hc

/-- The prescribed initial gaps fit into one interval of length one plus the gap. See `thm:holes`. -/
theorem alignedBound (d : ℕ) (G : Fin (d+2) → Coord (d+1) → Prop)
    (hc : ∀ x, ∃ c, G c x) (hg : prefixGap G)
    (s : Fin (d+2) → ℝ) (t g : ℝ) (hp : 0 < g)
    (hs : ∀ c, s c ∈ Set.Icc t (t+1)) (hh : ∀ c, hole G 0 c (s c) g) :
    ((d : ℝ)+1) * g ≤ 1 := by
  let F := fun c => Set.Ioo (s c) (s c + g)
  have hd : Pairwise (Function.onFun Disjoint F) := by
    intro a b h
    apply Set.disjoint_left.mpr
    intro y hy hz
    exact distinctHoles d G hc hg a b h y
      (fun x hx => hh a x (hx.symm ▸ hy.1) (hx.symm ▸ hy.2))
      (fun x hx => hh b x (hx.symm ▸ hz.1) (hx.symm ▸ hz.2))
  have hs' : (⋃ i, F i) ⊆ Set.Ioo t (t+1+g) := by
    refine Set.iUnion_subset fun i y hy =>
      ⟨(hs i).1.trans_lt hy.1, hy.2.trans_le (add_le_add_left (hs i).2 _)⟩
  have hv (i) : volume.real (F i) = g := by
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hle := measureReal_mono (μ := volume) hs' (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  rw [measureReal_iUnion_fintype hd (fun _ => measurableSet_Ioo)
    (fun _ => by unfold F; rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)] at hle
  simp only [hv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)] at hle
  push_cast at hle
  linarith

end TieVolume
