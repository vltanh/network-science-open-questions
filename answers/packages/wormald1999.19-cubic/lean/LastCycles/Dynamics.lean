module

public import LastCycles.BirthRate

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A V : Type} [Fintype A] [Fintype V]
  {d n k M i t : ℕ} {x h S : ℝ}
  {E H : Finset (A × A)} {q : A → ℕ} {f : A ↪ V} {G J : Graph V}
  {a b : A} {u v : V} {e : A × A} {R : Profile A}
variable {m η c C : ℝ}

def slack (d : ℕ) (m a b : ℝ) := deathError d m a + m*b

def velocity (d : ℕ) (m a b : ℝ) := slack d m a b + (2*a+m*b)

def linearCost (d : ℕ) (m a b S : ℝ) :=
  slack d m a b + coeff d S * (m+4)*b

def inlet (d : ℕ) (E : Finset (A × A)) (q : A → ℕ) (f : A ↪ V) (G : Graph V) (x : ℝ) :=
  (∑ u ∈ charged q, reward d E (raise q u) f G) + coeff d x * birth d E q f G

lemma coeff_nonneg (d : ℕ) (x : ℝ) : 0 ≤ coeff d x :=
  inv_nonneg.mpr (poisson_nonneg _ (le_max_right _ _))

lemma coeff_difference (s : Bulk d i m G) (hx : 0 ≤ x) (hS : x ≤ S)
    (hη : 0 < η) (hs : stepSize d G ≤ η) :
    |2 * rate d G * sizeR V - coeff d x| ≤
      coeff d S * (m+4) * weight d η G x := by
  have hh := rate_ge s.toStage
  have he := rate_le s.toStage
  have hm := s.posM
  have hp := poisson_pos s.degree hx
  have hn := s.size
  have ht := s.step
  have hw := weight_le hη d G x
  have hf := abs_le.mp (weight_discrepancy hη d G x)
  have h₁ : coeff d x ≤ coeff d S := by
    rw [coeff_eq d hx,coeff_eq d (hx.trans hS)]
    exact inv_anti₀ (poisson_pos s.degree (hx.trans hS))
      (poisson_antitone d hx hS)
  let C := 2 * rate d G * sizeR V
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) s.posRate.le) hn.le
  have h₂ : C * freq d G = 2 * rate d G * avail d G := by
    unfold C freq
    field_simp
  have h₃ : |C * poisson d x - 1| ≤ (m+4) * weight d η G x := by
    have hr : C*weight d η G x ≤ m * weight d η G x :=
      mul_le_mul_of_nonneg_right s.rare (hη.le.trans hw)
    have ha := mul_le_mul_of_nonneg_left hf.1 hC
    have hb := mul_le_mul_of_nonneg_left hf.2 hC
    unfold discrepancy at ha hb
    rw [abs_le]
    constructor <;> linarith
  rw [mul_assoc (coeff d S)]
  refine le_trans ?_ (mul_le_mul h₁ h₃ (abs_nonneg _) (coeff_nonneg _ _))
  rw [coeff_eq d hx,← div_eq_inv_mul,le_div_iff₀ hp,← abs_of_pos hp,← abs_mul]
  rw [abs_of_pos hp]
  change |(C-_) * _| ≤ _
  rw [sub_mul,inv_mul_cancel₀ hp.ne']

lemma slack_nonneg (d : ℕ) (hm : 0 ≤ m) (ha : 0 ≤ x) (hb : 0 ≤ h) :
    0 ≤ slack d m x h := by unfold slack deathError; positivity

lemma reward_step (s : Bulk d i m G) (he : oriented E) (q : A → ℕ) (f : A ↪ V) :
    |drift d G (reward d E q f) -
      (hazard d E q f G + (2*rate d G*sizeR V)*birth d E q f G)| ≤
      slack d m (sizeR A) (#E) * stepSize d G * boost E f G := by
  by_cases hp : present E f G
  · rw [← sub_sub]
    refine (abs_sub _ _).trans ?_
    have hn : 0 ≤ (2*rate d G*sizeR V)*birth d E q f G :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) s.posRate.le) s.size.le)
        (birth_nonneg _ _ _ _ _)
    rw [abs_of_nonneg hn]
    refine (add_le_add (death_bound s hp q) (small_birth s hp q)).trans ?_
    unfold slack
    exact le_of_eq (by ring)
  rw [only_birth s.toStage he hp,hazard_zero (fun h => hp h.1),zero_add,sub_self,abs_zero]
  have ha : 0 ≤ sizeR A := by unfold sizeR; positivity
  exact mul_nonneg (mul_nonneg (slack_nonneg d s.posM.le ha (Nat.cast_nonneg _))
    s.step.le) (boost_pos s _ _).le

lemma reward_velocity (s : Bulk d i m G) (he : oriented E) (q : A → ℕ) (f : A ↪ V) :
    |drift d G (reward d E q f)| ≤
      velocity d m (sizeR A) (#E) * boost E f G := by
  have hp := boost_pos s E f
  have hm := s.posM
  have ht := s.step
  have ha : 0 ≤ sizeR A := by unfold sizeR; positivity
  have hc : (#(charged q):ℝ) ≤ sizeR A := by exact_mod_cast card_le_univ (charged q)
  have h₁ : |hazard d E q f G| ≤ 2*sizeR A * boost E f G := by
    let p := reward d E q f G
    have hn : 0 ≤ p := reward_nonneg _ _ _ _ _
    have hb := mul_le_mul hc (reward_le s (Subset.refl E) q f) hn ha
    have hg := sum_le_sum (s:=charged q)
      fun u _ => reward_le s (Subset.refl E) (raise q u) f
    rw [sum_const,nsmul_eq_mul] at hg
    have hl := sum_nonneg (s:=charged q) fun u _ =>
      reward_nonneg d E (raise q u) f G
    have hu := mul_nonneg (Nat.cast_nonneg (#(charged q)) (α:=ℝ)) hn
    unfold p at hu
    rw [hazard,abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_right hc hp.le,mul_nonneg ha hp.le]
  let C := 2 * rate d G * sizeR V
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) s.posRate.le) s.size.le
  have h₂ : |C * birth d E q f G| ≤ m * ((#E:ℝ) * boost E f G) := by
    rw [abs_of_nonneg (mul_nonneg hC (birth_nonneg _ _ _ _ _))]
    exact mul_le_mul s.rare (birth_le s _ _ _) (birth_nonneg _ _ _ _ _) hm.le
  have h₃ := reward_step s he q f
  have hx : slack d m (sizeR A) (#E) * stepSize d G * boost E f G ≤
      slack d m (sizeR A) (#E) * boost E f G :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (slack_nonneg d hm.le ha (Nat.cast_nonneg _)) (by linarith [s.step_small])) hp.le
  have hh := abs_add_le (hazard d E q f G) (C * birth d E q f G)
  have hf := abs_sub_abs_le_abs_sub (drift d G (reward d E q f))
    (hazard d E q f G + C * birth d E q f G)
  unfold velocity C at *
  linarith

lemma linear_error (s : Bulk d i m G) (he : oriented E) (q : A → ℕ) (f : A ↪ V)
    (hx : 0 ≤ x) (hS : x ≤ S) (hη : 0 < η) (hs : stepSize d G ≤ η) :
    |drift d G (reward d E q f) -
      (-(#(charged q):ℝ) * reward d E q f G + inlet d E q f G x)| ≤
      linearCost d m (sizeR A) (#E) S * fund E f d η G x := by
  have hm := s.posM
  have hp := boost_pos s E f
  have ha : 0 ≤ sizeR A := by unfold sizeR; positivity
  have hw := weight_le hη d G x
  have hc := coeff_nonneg d S
  have hh := mul_le_mul (coeff_difference s hx hS hη hs)
    (birth_le s E q f) (birth_nonneg _ _ _ _ _) (mul_nonneg (mul_nonneg hc
      (by positivity)) (hη.le.trans hw))
  rw [← abs_of_nonneg (birth_nonneg d E q f G),← abs_mul] at hh
  have ht := (reward_step s he q f).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hs.trans hw)
      (slack_nonneg d hm.le ha (Nat.cast_nonneg _))) hp.le)
  rw [inlet,← add_assoc,← hazard]
  rw [abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  obtain ⟨h₃,h₄⟩ := abs_le.mp hh
  unfold linearCost fund
  constructor <;> linarith

end LastCycles
