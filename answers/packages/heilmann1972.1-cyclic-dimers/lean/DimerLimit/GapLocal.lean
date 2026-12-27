module

public import DimerLimit.GapExchange
public import Mathlib.Tactic.FieldSimp

public section

open Finset

namespace DimerLimit.Gap

variable {V : Type*} [DecidableEq V] {G M : Edges V} {S : Finset V} {b : Finset V → ℝ}
    {u v w : V} {e : Finset V} {T R a : ℝ}

theorem neighbor (g : Pairs G) (he : e ∈ G) (hu : u ∈ e) :
    ∃ v, u ≠ v ∧ e = {u,v} := by
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (g e he)
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl
  · exact ⟨_,ne,rfl⟩
  · exact ⟨_,ne.symm,pair_comm _ _⟩

theorem incident_one (hb : ∀ e ∈ G, 0 ≤ b e) (u : V) :
    ∑ e ∈ incident G u, marginal G b e ≤ 1 := by
  have eq : mean G b (fun M => (#(incident M u) : ℝ)) =
      ∑ e ∈ incident G u, marginal G b e := by
    apply mean_card (incident G u) (fun e M => e ∈ M) (fun M => incident M u)
    intro M hm e
    simp only [incident,mem_filter]
    exact ⟨fun a => ⟨⟨(mem_ensemble.mp hm).1 a.1,a.2⟩,a.1⟩,fun a => ⟨a.2,a.1.2⟩⟩
  rw [← eq]
  apply le_trans _ (mean_const hb 1).le
  apply mean_mono hb
  intro M hm
  rcases incident_cases (mem_ensemble.mp hm).2 u with h|⟨e,_,_,h⟩ <;> simp [h]

theorem cost_sum (hb : ∀ e ∈ G, 0 ≤ b e) (pr : 0 ≤ R) (sub : M ⊆ incident G u)
    (floor : ∀ e ∈ M, ∃ v, e = {u,v} ∧ 1 ≤ R * joint G b u v) :
    ∑ e ∈ M, b e ≤ R := by
  have cmp (e) (he : e ∈ M) : b e ≤ R * marginal G b e := by
    have eg := (mem_filter.mp (sub he)).1
    obtain ⟨v,rfl,f⟩ := floor e he
    rw [marginal_eq eg,mul_left_comm]
    exact le_mul_of_one_le_right (hb _ eg) f
  apply le_trans (sum_le_sum cmp)
  rw [← mul_sum]
  have le : ∑ e ∈ M, marginal G b e ≤ 1 := by
    exact le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => prob_nonneg hb _))
      (incident_one hb u)
  exact mul_le_of_le_one_right pr le

theorem boundary_sum (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e) (pr : 0 ≤ R) (us : u ∈ S)
    (floor : ∀ v ∉ S, v ∈ covered G → 1 ≤ R * joint G b u v) :
    ∑ e ∈ crossing G S u, b e ≤ R := by
  apply cost_sum hb pr (filter_subset _ _ : crossing G S u ⊆ incident G u)
  intro e he
  obtain ⟨eg,ue,out⟩ := mem_crossing.mp he
  obtain ⟨v,_,rfl⟩ := neighbor g eg ue
  exact ⟨v,rfl,floor v (fun vs => out (insert_subset us (singleton_subset_iff.mpr vs)))
    (mem_biUnion.mpr ⟨_,eg,by simp⟩)⟩

theorem arithmetic {m n p q d : ℝ} (hT : 1 ≤ T) (hr : 1 ≤ R)
    (hm : 1 ≤ m) (hn : m ≤ n) (pa : 0 ≤ a) (pd : 0 ≤ d)
    (err : 16*T^2*n^3*R*a ≤ 1) (f : 1 ≤ T*p)
    (c : p ≤ q + m*((1+R)*a)) (x : d*q ≤ (1+m*R)*a) : 4*T*n^2*d ≤ 1 := by
  have ht := zero_lt_one.trans_le hT
  have nr := hm.trans hn
  have pm := zero_lt_one.trans_le hm
  have pn := zero_lt_one.trans_le nr
  have pr := zero_lt_one.trans_le hr
  have mR := one_le_mul_of_one_le_of_one_le hm hr
  have small : 16*T*n*R*a ≤ 1 := by
    have scale := one_le_mul_of_one_le_of_one_le hT (one_le_pow₀ nr (n := 2))
    calc
      _ ≤ (16*T*n*R*a)*(T*n^2) := le_mul_of_one_le_right (by positivity) scale
      _ = 16*T^2*n^3*R*a := by ring
      _ ≤ _ := err
  have ish : 1 ≤ 2*T*q := by
    have h : m*((1+R)*a) ≤ n*((2*R)*a) :=
      mul_le_mul hn (mul_le_mul_of_nonneg_right (by linarith) pa) (by positivity) pn.le
    have j := mul_le_mul_of_nonneg_left (c.trans (add_le_add_right h q)) ht.le
    linarith only [small,f,j]
  have y : d*q ≤ (2*n*R)*a := by
    apply x.trans
    apply mul_le_mul_of_nonneg_right _ pa
    linarith only [mR,mul_le_mul_of_nonneg_right hn pr.le]
  calc
    _ ≤ 4*T*n^2*d * (2*T*q) := le_mul_of_one_le_right (by positivity) ish
    _ = (8*T^2*n^2)*(d*q) := by ring
    _ ≤ (8*T^2*n^2)*((2*n*R)*a) := mul_le_mul_of_nonneg_left y (by positivity)
    _ = 16*T^2*n^3*R*a := by ring
    _ ≤ _ := err

theorem no_gap (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e)
    (hT : 1 ≤ T) (mon : ∀ v, 1 ≤ T * vacancy G b v)
    (odd : #S % 2 = 1 →
      T + 1 ≤ T * ((#S : ℝ) - 2 * (∑ e ∈ inside G S, marginal G b e)))
    {n : ℝ} (hm : 2 ≤ #S) (le : (#S : ℝ) ≤ n)
    (hr : 1 ≤ R) (pa : 0 ≤ a) (err : 16*T^2*n^3*R*a ≤ 1)
    (outside : ∀ w ∈ S, ∑ e ∈ crossing G S w, b e ≤ R)
    (low : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → joint G b u v ≤ a) : False := by
  have ht := zero_lt_one.trans_le hT
  have cm : 1 ≤ (#S : ℝ) := by exact_mod_cast (show 1 ≤ #S by omega)
  have pn := zero_lt_one.trans_le (cm.trans le)
  have sz : T*(#S : ℝ)^2 < 4*T*n^2 := by
    have s := pow_le_pow_left₀ (by positivity) le 2
    have j := mul_le_mul_of_nonneg_left s ht.le
    linarith only [j,show 0 < T*n^2 by positivity]
  apply closed_set_pair g hb hT mon hm sz odd
  intro u us z zs ne
  have p (y) (ys : y ∈ S.erase u) := low u us y (mem_erase.mp ys).2 (mem_erase.mp ys).1.symm
  exact arithmetic hT hr cm le pa (prob_nonneg hb _) err (mon u)
    (isolation_cost hb pa (zero_le_one.trans hr) outside p)
    (stopped_exchange g hb pa us (mem_erase.mpr ⟨ne.symm,zs⟩) outside p)

end DimerLimit.Gap
