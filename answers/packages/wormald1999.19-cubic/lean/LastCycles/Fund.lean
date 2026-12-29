module

public import LastCycles.Draw

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A V : Type} [Fintype V]
  {d n k M i t : ℕ} {x h S : ℝ}
  {E H : Finset (A × A)} {q : A → ℕ} {f : A ↪ V} {G J : Graph V}
  {a b : A} {u v : V} {e : A × A} {R : Profile A}
variable {m η c C : ℝ}

def fundGrowth (d : ℕ) (m : ℝ) (a : ℕ) := weightGrowth d m + a * m * weightCap d

lemma fund_pos (s : Bulk d i m G) (E : Finset (A × A)) (f : A ↪ V)
    (hη : 0 < η) (x : ℝ) : 0 < fund E f d η G x :=
  mul_pos (boost_pos s _ _) (hη.trans_le (weight_le hη d _ _))

lemma fundGrowth_nonneg (d : ℕ) (hm : 0 ≤ m) (a : ℕ) : 0 ≤ fundGrowth d m a := by
  unfold fundGrowth weightGrowth weightCap
  positivity

lemma fund_empty (E : Finset (A × A)) (f : A ↪ V) (d : ℕ) (η : ℝ)
    (hV : 0 < sizeR V) : fund E f d η emptyGraph 0 = η := by
  rw [fund,boost_empty,one_mul,weight,energy_empty _ hV,mul_zero,add_zero]

lemma fund_jump (s : Bulk d i m G) (he : oriented E)
    (hp : (u,v) ∈ options d univ G) (hx : 0 ≤ x) (hη : 0 < η) (hs : stepSize d G ≤ η)
    (f : A ↪ V) :
    fund E f d η (link G u v) (x+stepSize d G) ≤
      boost E f G * weight d η (link G u v) (x+stepSize d G) +
        ∑ e ∈ E, if drawn f e (u,v) then sizeR V * weightCap d * fund E f d η G x else 0 := by
  have hc : 0 ≤ weightCap d := by unfold weightCap; positivity
  have hz := mul_nonneg (mul_nonneg s.size.le hc) (fund_pos s E f hη x).le
  have hnn (e : A × A) (_ : e ∈ E) :
      0 ≤ if drawn f e (u,v) then sizeR V * weightCap d * fund E f d η G x else 0 :=
    by split <;> first | exact hz | exact le_rfl
  by_cases h : ∃ e ∈ E, drawn f e (u,v)
  · obtain ⟨e,he',hb⟩ := h
    have hr := single_le_sum hnn he'
    rw [ite_eq_left hb] at hr
    refine le_trans ?_ (hr.trans
      (le_add_of_nonneg_left (mul_nonneg (boost_pos s _ _).le
        (hη.trans_le (weight_le hη _ _ _)).le)))
    rw [fund,boost_add s he he' hp hb]
    refine (mul_le_mul_of_nonneg_left (weight_next s hp hx hη hs)
      (mul_nonneg s.size.le (boost_pos s _ _).le)).trans ?_
    rw [fund]; exact le_of_eq (by ring)
  rw [fund,boost,supply_fixed h]
  exact le_add_of_nonneg_right (sum_nonneg hnn)

lemma fund_growth (s : Bulk d i m G) (he : oriented E)
    (hx : 0 ≤ x) (hη : 0 < η) (hs : stepSize d G ≤ η)
    (hs' : stepSize d G ≤ η^2) (f : A ↪ V) :
    mean d G (fun J => fund E f d η J (x+stepSize d G)) ≤
      (1 + fundGrowth d m (#E) * stepSize d G) * fund E f d η G x := by
  let a := sizeR V * weightCap d * fund E f d η G x
  have ha : 0 ≤ a :=
    mul_nonneg (mul_nonneg s.size.le (by unfold weightCap; positivity))
      (fund_pos s E f hη x).le
  let w := fun J : Graph V => weight d η J (x+stepSize d G)
  let p := options d univ G
  have h₀ : 0 < (#p:ℝ) := s.card_pos
  have ht := s.step
  have h₁ : 2 * sizeR V ≤ m * stepSize d G * #p := by
    have h := s.rare
    change 2 * ((#p:ℝ) * stepSize d G)⁻¹ * sizeR V ≤ m at h
    field_simp at h
    linarith
  have h₂ (e : A × A) (_ : e ∈ E) :
      (∑ u ∈ p, if drawn f e u then a else 0) ≤
        m * stepSize d G * #p * weightCap d * fund E f d η G x := by
    rw [← sum_filter (drawn f e) (fun _ => a),sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (show (#(p.filter (drawn f e)):ℝ) ≤ 2 by
      exact_mod_cast draw_upper f e d G) ha).trans ?_
    unfold a
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ (by unfold weightCap; positivity)) (fund_pos s _ _ hη x).le
  have h₃ := weight_drift s hx hη hs'
  change (∑ u ∈ p, w (link G u.1 u.2)) / #p ≤ _ at h₃
  rw [div_le_iff₀ h₀] at h₃
  rw [mean,div_le_iff₀ s.card_pos]
  refine (sum_le_sum (s:=p) fun u hu => fund_jump s he (u:=u.1) (v:=u.2) hu hx hη hs f).trans ?_
  rw [sum_add_distrib,← mul_sum,Finset.sum_comm (s:=p) (t:=E)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₃ (boost_pos s E f).le)
    (sum_le_sum h₂)).trans ?_
  rw [sum_const,nsmul_eq_mul,fundGrowth]
  unfold p fund
  exact le_of_eq (by ring)

end LastCycles
