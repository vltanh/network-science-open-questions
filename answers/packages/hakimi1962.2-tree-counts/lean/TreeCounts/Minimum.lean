module

public import TreeCounts.Displacement
public import TreeCounts.Tangency

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TreeCounts

variable {V : Type*} [Fintype V] [DecidableEq V] {A B C G : Matrix V V ℝ} {p : V → ℝ} {d : V → ℕ} {h : V}

structure Minimizes (d : V → ℕ) (h : V) (X : Matrix V V ℝ) : Prop extends Realizes d X where
  integral : Whole X
  least : ∀ Y, Realizes d Y → Whole Y → count h X ≤ count h Y

/-- Adding a coordinate projection to the Laplacian gives a matrix whose
determinant is exactly the corresponding principal cofactor. -/
noncomputable def anchored (h : V) (X : Matrix V V ℝ) :=
  lap X + vecMulVec (Pi.single h 1) (Pi.single h 1)

lemma anchor_det (ha : Realizes d A) (h : V) : (anchored h A).det = count h A := by
  rw [anchored,det_rank_one h _ _ _ (lap_psd_of ha.symm ha.nonneg).isHermitian (lap_zero A)]
  · simp [count,Pi.single_apply]
  simp [Pi.single_apply]

lemma anchor_psd (ha : Realizes d A) (h : V) : (anchored h A).PosSemidef := by
  have ht := Matrix.posSemidef_vecMulVec_self_star (Pi.single h (1:ℝ))
  rw [star_trivial] at ht
  exact (lap_psd_of ha.symm ha.nonneg).add ht

lemma anchored_degree (ha : Realizes d A) (h : V) :
    anchored h A = diagonal (fun i => (d i : ℝ)) - A +
      vecMulVec (Pi.single h 1) (Pi.single h 1) := by
  simp only [anchored,lap,funext ha.rows]

lemma min_midpoint (ha : Minimizes d h A) (hp : 0 < count h A)
    (hb : Realizes d B) (hi : Whole B) (hc : Realizes d C) (hj : Whole C)
    (he : B+C = A+A) : B = A := by
  have hs : (anchored h A).PosDef := by
    rw [(anchor_psd ha.toRealizes h).posDef_iff_det_ne_zero,anchor_det ha.toRealizes]
    exact hp.ne'
  have hm : anchored h B + anchored h C = anchored h A + anchored h A := by
    rw [anchored_degree hb,anchored_degree hc,anchored_degree ha.toRealizes]
    have hf : C = A+A-B := by rw [← he,add_sub_cancel_left]
    rw [hf]
    abel
  have ht := strict_midpoint hs (anchor_psd hb h) (anchor_psd hc h) hm
    (by rw [anchor_det ha.toRealizes,anchor_det hb]; exact ha.least B hb hi)
    (by rw [anchor_det ha.toRealizes,anchor_det hc]; exact ha.least C hc hj)
  rw [anchored_degree hb,anchored_degree ha.toRealizes] at ht
  simpa using ht

theorem no_perturbation (ha : Minimizes d h A) (hp : 0 < count h A)
    (hg : G.IsHermitian) (hw : Whole G) (hz : ∀ i, ∑ j, G i j = 0)
    (hb : ∀ i j, |G i j| ≤ A i j) : G = 0 := by
  have hd (i : V) : G i i = 0 := abs_nonpos_iff.mp ((hb i i).trans_eq (ha.loopless i))
  have hu : Realizes d (A+G) := by
    refine ⟨ha.symm.add hg,fun i => by simp [ha.loopless,hd],fun i j => ?_,fun i => ?_⟩
    · rw [Matrix.add_apply]
      linarith [(abs_le.mp (hb i j)).1]
    rw [← ha.rows]
    simp [degree,sum_add_distrib,hz]
  have hv : Realizes d (A-G) := by
    refine ⟨ha.symm.sub hg,fun i => by simp [ha.loopless,hd],fun i j => ?_,fun i => ?_⟩
    · exact sub_nonneg.mpr (abs_le.mp (hb i j)).2
    rw [← ha.rows]
    simp [degree,sum_sub_distrib,hz]
  have hu' : Whole (A+G) := by
    intro i j
    obtain ⟨a,ha⟩ := ha.integral i j
    obtain ⟨b,hb⟩ := hw i j
    exact ⟨a+b,by simp [ha,hb]⟩
  have hv' : Whole (A-G) := by
    intro i j
    obtain ⟨a,ha⟩ := ha.integral i j
    obtain ⟨b,hb⟩ := hw i j
    exact ⟨a-b,by simp [ha,hb]⟩
  exact add_left_cancel ((min_midpoint ha hp hu hu' hv hv' (by abel)).trans (add_zero A).symm)

noncomputable def quad (a b c e : ℝ) := a*c*(b+e) + b*e*(a+c)

theorem transfer {a b c e : ℝ} (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
    (hab : a ≤ b) (hcb : c ≤ b) :
    let t := min a c
    quad (a-t) (b+t) (c-t) (e+t) < quad a b c e := by
  let t := min a c
  have ht : 0 < t := lt_min ha hc
  have heq : quad (a-t) (b+t) (c-t) (e+t) - quad a b c e =
      t * (2*(a*c-b*e) - t*(a+b+c+e)) := by unfold quad; ring
  apply sub_neg.mp
  rw [heq]
  apply mul_neg_of_pos_of_neg ht
  have hm : a*c = t * max a c := by
    unfold t
    rw [min_mul_max]
  have hk : 2 * max a c < a+b+c+e := by
    rcases max_choice a c with h|h <;> rw [h] <;> linarith
  nlinarith only [hm,mul_lt_mul_of_pos_left hk ht, mul_pos (ha.trans_le hab) he]

end TreeCounts
