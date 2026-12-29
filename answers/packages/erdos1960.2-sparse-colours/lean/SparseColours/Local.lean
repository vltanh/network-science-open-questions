module

public import SparseColours.Potential

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

namespace Frame

variable (p : Frame V)
variable {r : ℕ} {x : Graph V} {u : V} {ε : ℝ}

def clip (r : ℕ) (u : V) (ε : ℝ) (x : Graph V) : ℝ := max (p.hazard r u x - ε) 0

lemma clip_nn (r : ℕ) (u : V) (ε : ℝ) (x : Graph V) : 0 ≤ p.clip r u ε x :=
  le_max_right _ _

lemma clip_le (r : ℕ) (u : V) (hε : 0 < ε) (x : Graph V) :
    p.clip r u ε x ≤ p.hazard r u x :=
  max_le (sub_le_self _ hε.le) (p.hazard_nn _ _ _)

lemma clip_error (r : ℕ) (u : V) (hε : 0 < ε) (x : Graph V) :
    p.hazard r u x ≤ p.clip r u ε x + ε * p.live r u x := by
  by_cases h : opt p.q x = r ∧ u ∈ active p.q x
  · rw [live,ite_eq_left h,mul_one]
    exact sub_le_iff_le_add.mp (le_max_left _ _)
  · have hh : p.hazard r u x = 0 := by
      by_cases hh : opt p.q x = r
      · simp only [hazard,hh,ite_true,p.zero_risk (fun hu => h ⟨hh,hu⟩)]
      · simp [hazard,hh]
    exact hh.le.trans (add_nonneg (p.clip_nn r u ε x)
      (mul_nonneg hε.le (p.live_nn r u x)))

lemma clip_step {ε n s d v : ℝ} (hn : 0 < n - 1) (he : 0 < ε) (he1 : ε ≤ 1)
    (hs : 1 ≤ s) (hd : 0 ≤ d) (hv : v ≤ s+d) :
    max ((v-1)/(n-1)-ε) 0 ≤
      (s-1)/(n-1) + 2 * (s+d) * (d * (ε*n+s+d)⁻¹) / (n-1) := by
  have h : 0 < ε*n+s+d := by
    have npos : 0 < n := by linarith
    have spos : 0 < s := by linarith
    positivity
  have hn' : 0 ≤ (s-1)/(n-1) + 2 * (s+d) * (d * (ε*n+s+d)⁻¹) / (n-1) :=
    add_nonneg (div_nonneg (by linarith) hn.le)
      (div_nonneg (mul_nonneg (by linarith) (by positivity)) hn.le)
  apply max_le _ hn'
  rcases le_or_gt ((v-1)/(n-1)-ε) 0 with h₀|h₀
  · exact h₀.trans hn'
  have hi := (lt_div_iff₀ hn).mp (sub_pos.mp h₀)
  have hh : d ≤ 2 * (s+d) * (d * (ε*n+s+d)⁻¹) := by
    rw [← mul_assoc,← div_eq_mul_inv,le_div_iff₀ h]
    nlinarith only [mul_le_mul_of_nonneg_right
      (show ε*n+s+d ≤ 2*(s+d) by linarith) hd]
  refine (sub_le_self _ he.le).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hn.le

lemma clip_grow (he : 0 < ε) (he1 : ε ≤ 1) (hx : opt p.q x = r)
    (e : Pair V) (hi : incident u e = true) :
    p.clip r u ε (e ::ₘ x) ≤
      p.hazard r u x + p.bonus ε x u (other u e) / (Fintype.card V - 1 : ℝ) := by
  by_cases h : opt p.q (e ::ₘ x) = r
  · unfold clip hazard
    rw [ite_eq_left h,ite_eq_left hx]
    exact clip_step p.nsub he he1 (by exact_mod_cast p.size1 x u) (by positivity)
      (by exact_mod_cast p.root_growth (h.trans hx.symm) hi)
  · refine (p.clip_le r u he _).trans ?_
    rw [hazard,ite_eq_right h]
    exact add_nonneg (p.hazard_nn _ _ _) (div_nonneg (p.bonus_nn he _ _ _) p.nsub.le)

lemma bonus_avg (he : 0 < ε) (hx : opt p.q x = r) (u : V) :
    ((∑ i, if u ≠ i then p.bonus ε x u i / (Fintype.card V - 1 : ℝ) else 0) /
      (Fintype.card V - 1 : ℝ)) ≤ 20 * avg (p.gap r u ε x) := by
  have hn := p.npos
  have hd := p.nsub
  have hh (i : V) : (if u ≠ i then p.bonus ε x u i / (Fintype.card V - 1 : ℝ) else 0)
      ≤ p.bonus ε x u i / (Fintype.card V - 1 : ℝ) :=
    by split
       · exact le_rfl
       · exact div_nonneg (p.bonus_nn he x u i) hd.le
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun i _ => hh i)) hd.le).trans ?_
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,← div_eq_mul_inv]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (p.bonus_sum he hx u) hd.le) hd.le).trans ?_
  rw [avg,pair_normalise]
  have hs : 0 ≤ ∑ e, p.gap r u ε x e := sum_nonneg (fun _ _ => p.gap_nn r u he x _)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right p.n2 hs]


def drift (r : ℕ) (u : V) (ε : ℝ) (x : Graph V) := avg (p.gap r u ε x)

lemma drift_nn (r : ℕ) (u : V) (he : 0 < ε) (x : Graph V) :
    0 ≤ p.drift r u ε x := avg_nonneg (p.gap_nn r u he x)

/-- Incident hazard is controlled by the drift under an ordinary insertion. -/
lemma incident_clip (he : 0 < ε) (he1 : ε ≤ 1) (hx : opt p.q x = r) (u : V) :
    avg (fun e => flag (incident u) e * p.clip r u ε (e ::ₘ x)) ≤
    (2 / Fintype.card V) * (p.hazard r u x + 20 * p.drift r u ε x) := by
  let f (i : V) := p.bonus ε x u i / (Fintype.card V - 1 : ℝ)
  have h (e : Pair V) : flag (incident u) e * p.clip r u ε (e ::ₘ x) ≤
      flag (incident u) e * p.hazard r u x + flag (incident u) e * f (other u e) := by
    rw [← mul_add]
    by_cases hi : incident u e = true
    · exact mul_le_mul_of_nonneg_left (p.clip_grow he he1 hx e hi) (flag_nn _ _)
    · simp [flag,hi]
  refine (avg_le h).trans ?_
  rw [avg_add,avg_mul,other_avg u f]
  change rate (incident u) * _ + _ ≤ _
  rw [incident_rate p.hn,← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (p.bonus_avg he hx u))
    (div_nonneg (by norm_num) p.npos.le)

/-- Weight with all occurrences incident to u erased. -/
def off (r : ℕ) (u : V) (x : Graph V) := p.D r (rest (incident u) x)

lemma off_nn (r : ℕ) (u : V) (x : Graph V) : 0 ≤ p.off r u x := p.D_nn _ _

lemma off_le (r : ℕ) (u : V) (x : Graph V) : p.off r u x ≤ p.D r x :=
  p.mono r (rest_le _ _)

def danger (r : ℕ) (u : V) (x : Graph V) := p.off r u x * p.hazard r u x

def small (r : ℕ) (u : V) (ε : ℝ) (x : Graph V) := p.off r u x * p.clip r u ε x

def growth (r : ℕ) (u : V) (ε : ℝ) (x : Graph V) := p.off r u x * p.drift r u ε x

lemma danger_nn (r : ℕ) (u : V) (x : Graph V) : 0 ≤ p.danger r u x :=
  mul_nonneg (p.off_nn _ _ _) (p.hazard_nn _ _ _)

lemma small_nn (r : ℕ) (u : V) (ε : ℝ) (x : Graph V) : 0 ≤ p.small r u ε x :=
  mul_nonneg (p.off_nn _ _ _) (p.clip_nn _ _ _ _)

lemma growth_nn (r : ℕ) (u : V) (he : 0 < ε) (x : Graph V) : 0 ≤ p.growth r u ε x :=
  mul_nonneg (p.off_nn _ _ _) (p.drift_nn _ _ he x)

lemma enter (he : 0 < ε) (hx : opt p.q x ≠ r) (u : V) (e : Pair V) :
    p.off r u x * p.clip r u ε (e ::ₘ x) ≤
      p.off (r-1) u x * charged p.q (r-1) x e := by
  refine (mul_le_mul_of_nonneg_left (p.clip_le r u he _) (p.off_nn _ _ _)).trans ?_
  by_cases hh : opt p.q (e ::ₘ x) = r
  · have hm := opt_mono p.q (Multiset.le_cons_self x e)
    have hs := opt_succ p.q x e
    have hc : opt p.q x = r-1 ∧ fatal p.q x e := by unfold fatal; omega
    have ho : p.off r u x = 1 := p.D_low ((opt_mono p.q (rest_le _ _)).trans_lt (by omega))
    rw [ho,one_mul,charged,ite_eq_left hc,mul_one]
    exact (p.hazard_le _ _ _).trans (p.D_ge _ _)
  · rw [hazard,ite_eq_right hh,mul_zero]
    exact mul_nonneg (p.off_nn _ _ _) (charged_nonneg _ _ _ _)

lemma small_insert (r : ℕ) (u : V) (he : 0 < ε) (he1 : ε ≤ 1) (x : Graph V) :
    avg (fun e => flag (incident u) e * p.small r u ε (e ::ₘ x)) ≤
      (2 / Fintype.card V) * (p.danger r u x + p.danger (r-1) u x + 20 * p.growth r u ε x) := by
  have hd : 0 ≤ (2 / Fintype.card V : ℝ) := by positivity
  have ho (e : Pair V) : flag (incident u) e * p.small r u ε (e ::ₘ x) =
      p.off r u x * (flag (incident u) e * p.clip r u ε (e ::ₘ x)) := by
    by_cases hi : incident u e = true
    · simp only [small,off,(incident_step _ hi x).2.1,mul_left_comm]
    · simp [flag,hi]
  by_cases hx : opt p.q x = r
  · simp only [ho,mul_avg]
    refine (mul_le_mul_of_nonneg_left (p.incident_clip he he1 hx u) (p.off_nn _ _ _)).trans ?_
    have h := p.danger_nn (r-1) u x
    unfold growth danger at *
    linarith only [mul_nonneg hd h]
  · have h (e : Pair V) : flag (incident u) e * p.small r u ε (e ::ₘ x) ≤
        p.off (r-1) u x * (flag (incident u) e * charged p.q (r-1) x e) := by
      rw [ho,mul_left_comm,mul_left_comm (p.off (r-1) u x)]
      exact mul_le_mul_of_nonneg_left (p.enter he hx u e) (flag_nn _ _)
    refine (avg_le h).trans ?_
    rw [mul_avg,p.incident_hazard,mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (p.danger_nn r u x)).trans (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (p.growth_nn _ _ he _)))) hd

end Frame

end SparseColours.Occ
