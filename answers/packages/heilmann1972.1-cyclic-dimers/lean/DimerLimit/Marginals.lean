module

public import DimerLimit.Box

@[expose] public section

open Finset

namespace DimerLimit

open Real

variable {V : Type*} {G M N : Edges V} {S e : Finset V}
    {x y z w b : Finset V → ℝ} {L : ℝ} {F H : Finset (Edges V)}
variable {a m : ℕ} {I : Type*} {c : Finset V → I} {r : I → ℝ}

noncomputable def budget (a m : ℕ) := (9*a+9:ℝ)*(m+1:ℝ)

theorem pow_exp (a : ℕ) : (2:ℝ)^a ≤ exp a := by
  have l : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) l a
  rwa [← exp_natCast_mul,mul_one] at h

theorem linear_budget (a m : ℕ) : (a:ℝ) ≤ budget a m := by
  unfold budget
  nlinarith [Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) m]


theorem budget_pos (a m : ℕ) : 0 < budget a m := by
  unfold budget
  positivity

theorem exp_budget (a m : ℕ) :
    (2:ℝ)^((9*a + 8)*m : ℕ) < exp (budget a m) := by
  refine lt_of_le_of_lt (pow_exp _) (exp_lt_exp.mpr ?_)
  unfold budget
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) m]

theorem low_budget {t : ℝ} (ht : 1 ≤ (2:ℝ)^a * t) (m : ℕ) :
    exp (-budget a m) ≤ t := by
  have h : (2:ℝ)^a ≤ exp (budget a m) := (pow_exp _).trans (exp_le_exp.mpr (linear_budget _ _))
  have p : 0 ≤ t := by
    by_contra! neg
    exact (show (2:ℝ)^a * t < 0 from mul_neg_of_pos_of_neg (by positivity) neg).not_ge
      (le_trans zero_le_one ht)
  rw [exp_neg,inv_le_iff_one_le_mul₀' (exp_pos _)]
  exact ht.trans (mul_le_mul_of_nonneg_right h p)

variable [DecidableEq V]

def Degree (G : Edges V) (a : ℕ) :=
  ∀ v, (#(incident G v) : ℝ) + 1 ≤ (2:ℝ)^a

def Deep (G : Edges V) (a : ℕ) (x : Finset V → ℝ) :=
  (∀ e ∈ G, 1 ≤ (2:ℝ)^a * x e) ∧
  (∀ u, 1 ≤ (2:ℝ)^a * slack G x u) ∧
    ∀ S : Finset V, 2 ≤ #S → #S % 2 = 1 →
      (2:ℝ)^a + 1 ≤ (2:ℝ)^a * ((#S : ℝ) -
        2 * (∑ e ∈ inside G S, x e))

theorem upper_marginals (g : Pairs G) (d : Degree G a) (dx : Deep G a x)
    (f : ∀ e ∈ G, profile (ensemble G) y e ≤ x e)
    {L : Finset ℝ} (size : #L ≤ m)
    (levels : ∀ z, z ∈ L ↔ ∃ e ∈ G, activity y e = z) :
    ∀ e ∈ G, y e < budget a m := by
  have sub {T : Edges V} (u : T ⊆ G) :
      ∑ e ∈ T, profile (ensemble G) y e ≤ ∑ e ∈ T, x e :=
    sum_le_sum (fun e he => f e (u he))
  have v (w) : 1 ≤ (2:ℝ)^a * vacancy G (activity y) w := by
    rw [vacancy_eq]
    apply (dx.2.1 w).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold slack
    linarith [sub (incident_subset (M := G) (u := w))]
  have r (S : Finset V) (n : 2 ≤ #S) (odd : #S % 2 = 1) :
      (2:ℝ)^a + 1 ≤ (2:ℝ)^a * ((#S : ℝ) - 2 *
        (∑ e ∈ inside G S, marginal G (activity y) e)) := by
    rw [← profile_eq]
    apply (dx.2.2 _ n odd).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [sub (inside_subset (M := G) (S := S))]
  intro e he
  exact exp_lt_exp.mp ((dyadic_activities g (activity_nonneg G y) a d v r size levels e he).trans_lt
    (exp_budget _ _))

/-- Every strict feasible invariant profile is realized by a finite
weighted matching law, with an explicit bound on the log activities. -/
theorem realize [Fintype I] (g : Pairs G) (o : OrbitClasses G c)
    (d : Degree G a) (dx : Deep G a x) (f : ConstantOn G c x) :
    ∃ y, Box G y (budget a (Fintype.card I)) ∧ ConstantOn G c y ∧
      ∀ e ∈ G, profile (ensemble G) y e = x e := by
  classical
  obtain ⟨r,p⟩ := minimum_exists G c x (budget_pos a (Fintype.card I)).le
  let y := fun e => r (c e)
  have cmp : ∀ e ∈ G, profile (ensemble G) y e ≤ x e :=
    fun e he => p.upper g o f he (low_budget (dx.1 e he) _)
  have l : #(G.image (activity y)) ≤ Fintype.card I := by
    have eq : G.image (activity y) = (G.image c).image (fun i => exp (r i)) := by
      rw [image_image]
      rfl
    rw [eq]
    exact card_image_le.trans (card_le_univ _)
  have hi := upper_marginals g d dx cmp l (fun _ => mem_image)
  refine ⟨y,fun e _ => abs_le.mpr ⟨p.1.1 (c e),p.1.2 (c e)⟩,class_constant G c r,?_⟩
  intro e he
  exact (cmp e he).antisymm (p.lower o f he (hi _ he))

theorem realize_min [Fintype I] (g : Pairs G) (o : OrbitClasses G c)
    (d : Degree G a) (dx : Deep G a x) (f : ConstantOn G c x) :
    ∃ y, Box G y (budget a (Fintype.card I)) ∧ ∀ z, cost G x y ≤ cost G x z := by
  obtain ⟨y,h,_,a⟩ := realize g o d dx f
  have eq (z : Finset V → ℝ) : cost G (profile (ensemble G) y) z = cost G x z := by
    refine congrArg (pressure G z - ·) (sum_congr rfl ?_)
    intro e he
    rw [a _ he]
  exact ⟨y,h,fun z => by simpa only [eq] using dual_min G y z⟩

end DimerLimit
