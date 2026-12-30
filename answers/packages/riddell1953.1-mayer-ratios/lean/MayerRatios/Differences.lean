module

public import MayerRatios.DiffTails
public import MayerRatios.DiffSchedule
public import MayerRatios.DiffCentral
public import MayerRatios.DiffOffsets
public import MayerRatios.Ghost

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Difference

/-- Higher differences on the exponential growth scale, uniformly over all interactions. -/
theorem differenceBounds (l : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ d : ℕ, 0 < d → ∀ f : Space d → ℝ,
      Repulsive f → ∀ n : ℕ, N ≤ n →
      let v := fun i => (growth f)⁻¹ ^ i * rooted f i
      |difference l v n| ≤ K * v n * (Real.log (n+1:ℝ) / Real.sqrt (n+1:ℝ))^l := by
  obtain ⟨A,hA,ha⟩ := local_bound l
  obtain ⟨N,hN⟩ := eventually_atTop.1 (schedule l)
  refine ⟨(A+2^l*6)*64^l,by positivity,N,?_⟩
  intro d hd f hf n hn v
  let t := Ghost.activity (growth f)⁻¹
  let h := scale n
  obtain ⟨hn',hL,hh,hu,he,hl,J,hJ,hj,hB⟩ := hN n hn
  obtain ⟨ht,ht'⟩ := Ghost.activity_bounds hd hf
  obtain ⟨a,hp,_,hs,hr⟩ := leafMixture hd hf
  obtain ⟨hpos,hlo⟩ := lower d hd f hf hn' hL
  have hbad (i : ℕ) (hi : n ≤ i) (hi' : i ≤ n+l) :
      |lost t h a n i| ≤ 6 * v n * h^l :=
    (lost_bound (zero_lt_one.trans_le ht) hh hi hp hs (fun j => (Ghost.cap hd hf j).2)
      hr (fun k m hb => offsets ht hh hu hl hj hJ he hi hi' hb)).trans (hB (v n) hpos hlo)
  refine le_trans (combine (zero_lt_one.trans_le ht) hp hs (mul_nonneg hA.le (pow_nonneg hh.le l))
    (ha t h ht ht' hh hu n he) hbad) (le_of_eq ?_)
  unfold v h scale
  ring

end
end MayerRatios
