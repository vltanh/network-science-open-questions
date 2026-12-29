module

public import SparseColours.Hellinger

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V] {m n Γ : ℕ}
variable {D F : Graph V → ℝ}
open Real (sqrt exp)
variable {q r : ℕ} [NeZero q]

open Filter Topology

lemma leaf_invariant (hq : 3 ≤ q) (r : ℕ) : ignoresLeaves (V:=V) (feasible q r) := by
  intro x e he
  have hn : degree (incident e.val.1) x = 0 := Multiset.card_eq_zero.mpr
    (Multiset.filter_eq_nil.mpr he)
  simp only [feasible,leaf_opt hq x e hn]

lemma success_moments (q : ℕ) [NeZero q] (r : ℕ) (hm : m ≤ n.choose 2) :
    let X := fun ω : Fresh (Fin n) m => feasible q r (edgeBag ω)
    let p := failureProb (Fin n) q r m
    avg X = 1-p ∧ variance X = p * (1-p) := by
  intro X p
  have h : avg X = 1-p := by
    unfold p
    rw [failure_formula q r (by simpa [lengthAll]),sub_sub_cancel,survivesAt]
    simp only [X,last_list,add_zero,edgeBag]
    congr!
  have hs (ω : Fresh (Fin n) m) : X ω ^2 = X ω := by unfold X feasible; split <;> norm_num
  refine ⟨h,?_⟩
  simp only [variance,hs,h]; ring

theorem relative_mass (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m < Γ*n →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r : ℕ,
      let p := failureProb (Fin n) q r m
      let p' := failureProb (Fin n) q r (m+1)
      n * (p' - p)^2 ≤ C * min p' (1-p) := by
  obtain ⟨D,hD,h⟩ := sensitivity Γ
  refine ⟨2*D,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (2*Γ+2)] with n hn h'
  intro m hm q _ hq r p p'
  have hh := hn m hm (feasible q r) (leaf_invariant hq r)
  have hm' := hm.trans (many_edges h')
  have h₁ := success_moments q r hm'.le
  have h₂ := success_moments q r (Nat.succ_le_of_lt hm')
  dsimp only at hh
  rw [h₁.1,h₂.1,h₁.2,h₂.2,sub_sub_sub_cancel_left] at hh
  have ht : p ≤ p' := failure_mono q _ _ (Nat.le_succ _)
  have hp₁ : p*(1-p) ≤ min p' (1-p) := by
    obtain ⟨h₁,h₂⟩ := failure_bounds (Fin n) q r m
    exact le_min ((mul_le_of_le_one_right h₁ (sub_le_self _ h₁)).trans ht)
      (mul_le_of_le_one_left (sub_nonneg.mpr h₂) h₂)
  have hp₂ : p'*(1-p') ≤ min p' (1-p) := by
    obtain ⟨h₁,h₂⟩ := failure_bounds (Fin n) q r (m+1)
    exact le_min (mul_le_of_le_one_right h₁ (sub_le_self _ h₁))
      ((mul_le_of_le_one_left (sub_nonneg.mpr h₂) h₂).trans (sub_le_sub_left ht _))
  refine hh.trans ?_
  rw [mul_comm 2,mul_assoc D 2,two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hp₁ hp₂) hD.le

lemma root_upper {s p z D d : ℝ} (hD : 0 < D)
    (h : s^2 * p^2 ≤ D * exp (-d * z)) : s*p ≤ sqrt D * exp (-(d/2)*z) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hD.le,← Real.exp_natCast_mul]
  rw [show ((2:ℕ):ℝ)*(-(d/2)*z) = -d*z by push_cast; ring]
  exact h

theorem late_mass (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      ∀ m : ℕ, meanAt q n r ≤ m → (m:ℝ) - meanAt q n r ≤ δ*n →
      let p := failureProb (Fin n) q r (m+1) - failureProb (Fin n) q r m
      let z := ((m:ℝ) - meanAt q n r)^2/n
      c * Real.exp (-C*z) ≤ Real.sqrt n * p ∧ Real.sqrt n * p ≤ C * Real.exp (-c*z) := by
  obtain ⟨c,C,δ,hc,hC,hδ,hl⟩ := local_mass q hq R
  obtain ⟨Γ,B,_,hv⟩ := enclosures hq R
  obtain ⟨D,hD,hr⟩ := relative_mass Γ
  obtain ⟨T,t,hT,ht,hs⟩ := upper_flux hq R
  refine ⟨min c (t/2),max C (sqrt (D*T)),min δ (1/2),by positivity,by positivity,by positivity,?_⟩
  filter_upwards [hv,hl,hr,eventually_ge_atTop 2] with n h h' hh hn
  intro r hr m hm hm' p z
  have hv' := (h r hr).upper
  rw [Fintype.card_fin] at hv'
  have ha : 0 ≤ (m:ℝ)-meanAt q n r := sub_nonneg.mpr hm
  have he := hm'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n))
  have h₀ : (m:ℝ) < (Γ:ℝ)*n := by
    linarith only [he,hv',show 0 < (n:ℝ) by positivity]
  have hz : 0 ≤ z := by unfold z; positivity
  constructor
  · have hw : |(m:ℝ)-meanAt q n r| ≤ δ*n := by
      rw [abs_of_nonneg ha]
      exact hm'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n))
    have hy := (h' r hr m hw).1
    rw [div_le_iff₀ (by positivity),mul_div_assoc] at hy
    rw [mul_comm (sqrt _)]
    exact (exp_coeff (by positivity) (min_le_left _ _) (le_max_left _ _) hz).trans hy
  · have hw : (sqrt n)^2 * p^2 ≤ D*T * exp (-t*z) := by
      rw [Real.sq_sqrt (by positivity),mul_assoc D T]
      refine (hh m (by exact_mod_cast h₀) q hq r).trans
        (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) hD.le)
      exact hs n hn r hr m hm (by linarith only [ha,he])
    exact (root_upper (by positivity) hw).trans
      (exp_coeff (by positivity) (le_max_right _ _) (min_le_right _ _) hz)

end SparseColours.Occ
