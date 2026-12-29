module

public import LastCycles.ProfileIntegral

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

open Filter Topology

variable {P : Graph V → ℝ}

lemma runTo_range (hp : ∀ J, P J ∈ Set.Icc 0 C) (d t : ℕ) (S x : ℝ) (G : Graph V) :
    runTo d P S t G x ∈ Set.Icc 0 C := by
  induction t generalizing G x with
  | zero => exact hp G
  | succ t ih =>
    rw [runTo]
    split
    · rename_i h
      have h₀ : 0 < (#(options d univ G):ℝ) := by exact_mod_cast card_pos.mpr h.1
      refine ⟨div_nonneg (sum_nonneg fun _ _ => (ih _ _).1) h₀.le,?_⟩
      rw [div_le_iff₀ h₀,mul_comm,← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun _ _ => (ih _ _).2
    exact hp _

lemma runTo_error (s : Stage d (M+t) G) (hM : 100*d^2 ≤ M)
    (hp : ∀ J, P J ∈ Set.Icc 0 C) (S x : ℝ) :
    |runTo d P S (M+t) G x - runTo d P S t G x| ≤
      C * track d early t G (S-x) := by
  have hc := (hp G).1.trans (hp G).2
  induction t generalizing G x
  all_goals
    by_cases he : S ≤ x
    · rw [runTo_fixed _ _ _ _ he,runTo_fixed _ _ _ _ he,sub_self,abs_zero]
      exact mul_nonneg hc (early_charge _ _ _ _ _)
    have hz := lt_of_not_ge he
  · rw [track,early,ite_eq_left (sub_nonneg.mpr hz.le),mul_one,show runTo d P S 0 G x = P G by rfl,abs_le]
    obtain ⟨h₁,h₂⟩ := runTo_range hp d (M+0) S x G
    obtain ⟨h₃,h₄⟩ := hp G
    constructor <;> linarith
  · rename_i t ih
    rw [Nat.add_succ,runTo,runTo,ite_eq_left ⟨s.live,hz⟩,ite_eq_left ⟨s.live,hz⟩]
    let U := fun J => runTo d P S (M+t) J (x+stepSize d G)
    let W := fun J => runTo d P S t J (x+stepSize d G)
    change |mean d G U - mean d G W| ≤ _
    rw [← mean_sub,← early_step s,← mean_scale]
    refine (mean_abs _ _ _).trans (mean_le ?_)
    intro u v h
    exact ih (s.next (hM.trans (Nat.le_add_right _ _)) h) _

lemma full_limit (hh : Horizon d k S) (hr : flow d R)
    (he : oriented E) (q : A → ℕ) :
    Tendsto (fun a : Placement A => runTo d (reward d E q a.2) S
      (d*a.1/2) emptyGraph 0) (large A) (𝓝 (R E q S)) := by
  have hp := prefix_limit hh hr he q
  have he' := (hh.early_vanishes (#E) 1).comp (tendsto_comap (f:=Sigma.fst (β:=fun n =>
    A ↪ Fin n)))
  rw [← sub_zero (R E q S)]
  have hg := hp.sub he'
  have hu := hp.add he'
  rw [sub_zero] at hg ⊢
  rw [add_zero] at hu
  have hb : ∀ᶠ a : Placement A in large A,
      |runTo d (reward d E q a.2) S (d*a.1/2) emptyGraph 0 -
        runTo d (reward d E q a.2) S (duration d k a.1) emptyGraph 0| ≤
        1 * (a.1:ℝ)^(#E) * track d early (duration d k a.1)
          (emptyGraph : Graph (Fin a.1)) S := by
    apply large_iff.mpr
    filter_upwards [eventually_ge_atTop k,(base_grows hh.scale).eventually_ge_atTop
      (100*d^2)] with n hn hm
    intro f
    have h : ∀ G : Graph (Fin n), reward d E q f G ∈ Set.Icc 0 (1*(n:ℝ)^(#E)) := by
      intro G
      refine ⟨reward_nonneg _ _ _ _ _,?_⟩
      unfold reward indicator sizeR
      rw [Fintype.card_fin]
      split <;> simp
    have hs := runTo_error (hh.stage hn hm) hm h S 0
    rw [sub_zero,Nat.add_comm (base k n),hh.time hn] at hs
    exact hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hu ?_ ?_
  · filter_upwards [hb] with a ha
    simp only [Function.comp_apply]
    linarith [(abs_le.mp ha).1]
  filter_upwards [hb] with a ha
  simp only [Function.comp_apply]
  linarith [(abs_le.mp ha).2]

/-- Uniform labelled pattern law at each fixed exposure, including degree reserves. See `thm:pattern`. -/
theorem patternLimit (d : ℕ) (hd : 2 ≤ d)
    {A : Type} [Fintype A] (R : Profile A) (hR : flow d R)
    (E : Finset (A × A)) (he : oriented E) (q : A → ℕ) (S : ℝ) (hS : 0 ≤ S) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ f : A ↪ Fin n,
      |(n:ℝ)^(#E) * runTo d (indicator (contains d E q f)) S (d*n/2) emptyGraph 0 -
        R E q S| ≤ ε := by
  obtain ⟨k,hk⟩ := horizon_exists (by omega : 1 ≤ d) hS
  have hh := full_limit hk hR he q
  intro ε hε
  filter_upwards [large_estimate hh ε hε] with n hn
  intro f
  have hr := hn f
  unfold reward at hr
  rw [runTo_scale,sizeR,Fintype.card_fin] at hr
  exact hr

end LastCycles
