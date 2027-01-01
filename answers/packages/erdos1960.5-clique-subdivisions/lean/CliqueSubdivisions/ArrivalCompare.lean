module

public import CliqueSubdivisions.ArrivalClock

@[expose] public section

namespace CliqueSubdivisions.Arrival.Transfer

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

variable {D b n : ℕ} {x δ : ℝ}

/-- Uniform count at a deterministic or randomly chosen prefix length. -/
def read (D : ℕ) (π : Ordering n) (k : ℕ) := supply (host (reveal π k)) D

def disagree (D b : ℕ) (π : Ordering n) (k l : ℕ) :=
  ¬ (hubs D b (reveal π k) ↔ hubs D b (reveal π l))

private lemma between {π : Ordering n} {k l : ℕ} (hn : 0 < n)
    (hk : |rescaled n D k - x| ≤ δ) (hl : |rescaled n D l - x| ≤ δ)
    (hd : disagree D b π k l) :
    byTime D (hubs D b) π (x+δ) ∧ ¬ byTime D (hubs D b) π (x-δ) := by
  obtain ⟨hk₁,hk₂⟩ := abs_le.mp hk
  obtain ⟨hl₁,hl₂⟩ := abs_le.mp hl
  constructor
  · by_contra he
    exact hd ⟨fun h => (he (byTime_of_step hn (by linarith only [hk₂]) h)).elim,
      fun h => (he (byTime_of_step hn (by linarith only [hl₂]) h)).elim⟩
  intro he
  exact hd ⟨fun _ => step_of_byTime hn (hubs_mono D b) (by linarith only [hl₁]) he,
    fun _ => step_of_byTime hn (hubs_mono D b) (by linarith only [hk₁]) he⟩

private lemma interval (D b n : ℕ) (x : ℝ) (hδ : 0 < δ) :
    prob uniformOrder (fun π : Ordering n =>
      byTime D (hubs D b) π (x+δ) ∧ ¬ byTime D (hubs D b) π (x-δ)) =
    prob uniformOrder (fun π : Ordering n => byTime D (hubs D b) π (x+δ)) -
      prob uniformOrder (fun π : Ordering n => byTime D (hubs D b) π (x-δ)) := by
  rw [prob,prob,prob,← sum_sub_distrib]
  apply sum_congr rfl
  intro π _
  by_cases hl : byTime D (hubs D b) π (x-δ)
  · have hu := earlier D (show x-δ ≤ x+δ by linarith only [hδ]) hl
    simp [hl,hu]
  simp [hl]

private lemma narrow (D b : ℕ) (x : ℝ) (hx : 0 < x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < x ∧
      tail (intensity D (x+δ)) b - tail (intensity D (x-δ)) b < ε := by
  let f (t : ℝ) := tail (intensity D (x+t)) b - tail (intensity D (x-t)) b
  have hc : Continuous f :=
    ((tail_continuous D b).comp (continuous_const.add continuous_id)).sub
      ((tail_continuous D b).comp (continuous_const.sub continuous_id))
  have he : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hf := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [show f 0 = 0 by simp [f]] using hf
  exact ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, t < x from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)).and
      (he.eventually_lt_const hε))).exists

lemma tail_vanish (a : ℝ) : Tendsto (tail a) atTop (𝓝 0) := by
  have h := (Histogram.atom_sum a).tendsto_sum_nat.const_sub 1
  rw [sub_self] at h
  exact h

variable {Y : ℕ → Type} [∀ n, Fintype (Y n)]
  {w : ∀ n, Y n → ℝ} {π : ∀ n, Y n → Ordering n} {R : ∀ n, Y n → ℕ} {M : ℕ → ℕ}

private lemma threshold (hw : ∀ n y, 0 ≤ w n y)
    (hπ : ∀ n (E : Ordering n → Prop), prob (w n) (fun y => E (π n y)) = prob uniformOrder E)
    (hD : 4 ≤ D) (hb : 0 < b)
    (hx : 0 < x) (hM : Tendsto (fun n => rescaled n D (M n)) atTop (𝓝 x))
    (hR : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => prob (w n)
      (fun y => δ ≤ |rescaled n D (R n y) - x|)) atTop (𝓝 0)) :
    Tendsto (fun n => prob (w n) (fun y => disagree D b (π n y) (M n) (R n y)))
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    exact Eventually.of_forall fun _ => hz.trans_le (prob_nonneg (hw _) _)
  intro z hz
  obtain ⟨r,hr,_,hz'⟩ := narrow D b x hx hz
  have hc (t : ℝ) := time_tail D b hD hb (fun _ => t) t tendsto_const_nhds
  have he := (hR r hr).add ((hc (x+r)).sub (hc (x-r)))
  rw [zero_add] at he
  have hm := (hM.sub_const x).abs
  rw [sub_self,abs_zero] at hm
  filter_upwards [eventually_gt_atTop 0,hm.eventually_le_const hr,he.eventually_lt_const hz']
    with n hn hk hu
  apply lt_of_le_of_lt _ hu
  rw [← interval D b n x hr,← hπ]
  apply prob_add (hw n)
  intro y hd hy
  exact between hn hk (lt_of_not_ge hy).le hd

/-- Prefix lengths converging to the same clock value give equal counts
with probability tending to one on the common ordering. -/
lemma agreement (hw : ∀ n y, 0 ≤ w n y)
    (hπ : ∀ n (E : Ordering n → Prop), prob (w n) (fun y => E (π n y)) = prob uniformOrder E)
    (hD : 4 ≤ D)
    (hx : 0 < x) (hM : Tendsto (fun n => rescaled n D (M n)) atTop (𝓝 x))
    (hR : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => prob (w n)
      (fun y => δ ≤ |rescaled n D (R n y) - x|)) atTop (𝓝 0)) :
    Tendsto (fun n => prob (w n)
      (fun y => read D (π n y) (M n) ≠ read D (π n y) (R n y))) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    exact Eventually.of_forall fun _ => hz.trans_le (prob_nonneg (hw _) _)
  intro z hz
  obtain ⟨K,hK,hz'⟩ := ((eventually_gt_atTop 0).and
    ((tail_vanish (intensity D x)).eventually_lt_const hz)).exists
  have h₁ : Tendsto (fun n => prob (w n) (fun y => K ≤ read D (π n y) (M n)))
      atTop (𝓝 (tail (intensity D x) K)) := by
    apply (step_tail D K hD hK M x hM).congr
    exact fun n => (hπ n (fun σ => hubs D K (reveal σ (M n)))).symm
  have h₂ := rare_union w hw
    (fun i : Fin K => fun n y => disagree D (i.val+1) (π n y) (M n) (R n y))
    (fun i => threshold hw hπ hD (Nat.succ_pos i.val) hx hM hR)
  have he := h₁.add h₂
  rw [add_zero] at he
  filter_upwards [he.eventually_lt_const hz'] with n hu
  apply lt_of_le_of_lt _ hu
  apply prob_add (hw n)
  intro y hd hn
  let u := read D (π n y) (M n)
  let v := read D (π n y) (R n y)
  change u ≠ v at hd
  change ¬ K ≤ u at hn
  refine ⟨⟨min u v,by omega⟩,?_⟩
  change ¬ (min u v + 1 ≤ u ↔ min u v + 1 ≤ v)
  omega

lemma compare {I : Type} [Fintype I] (X Z : ∀ n, Y n → I → ℕ) (hw : ∀ n y, 0 ≤ w n y)
    (he : ∀ i, Tendsto (fun n => prob (w n) (fun y => X n y i ≠ Z n y i)) atTop (𝓝 0))
    (E : (I → ℕ) → Prop) :
    Tendsto (fun n =>
      prob (w n) (fun y => E (X n y)) - prob (w n) (fun y => E (Z n y))) atTop (𝓝 0) := by
  let R n (y : Y n) := ∃ i, X n y i ≠ Z n y i
  have hu : Tendsto (fun n => prob (w n) (R n)) atTop (𝓝 0) :=
    rare_union w hw (fun i n y => X n y i ≠ Z n y i) he
  have hl := hu.neg
  rw [neg_zero] at hl
  have hh (n : ℕ) (y : Y n) (hn : ¬ R n y) : X n y = Z n y :=
    funext fun i => by_contra fun hd => hn ⟨i,hd⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu ?_ ?_
  · intro n
    rw [neg_le,neg_sub,sub_le_iff_le_add']
    apply prob_add (hw n)
    intro y hz hx
    exact by_contra fun hn => hx ((hh n y hn).symm ▸ hz)
  intro n
  rw [sub_le_iff_le_add']
  apply prob_add (hw n)
  intro y hx hz
  exact by_contra fun hn => hz (hh n y hn ▸ hx)

end

end CliqueSubdivisions.Arrival.Transfer
