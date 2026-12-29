module

public import LateClique.Root
public import LateClique.Mass

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V : Type} [Fintype V] {d b i M t : ℕ} {G : Graph V} {x y : ℝ}


open Real

variable {c : ℝ}

lemma product_real {I : Type} (S : Finset I) {f g : I → ℝ}
    (hf : ∀ v, 0 ≤ f v) (h : ∀ v, f v ≤ g v) :
    ∏ v ∈ S, f v ≤ ∏ v ∈ S, g v := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S hv ih =>
    rw [prod_insert hv,prod_insert hv]
    exact mul_le_mul (h v) ih (prod_nonneg fun x _ => hf x) ((hf v).trans (h v))

lemma product_linear {I : Type} (S : Finset I) (f : I → ℝ) (hf : ∀ v, 0 ≤ f v) :
    1 + (∑ v ∈ S, f v) ≤ ∏ v ∈ S, (1+f v) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S hv ih =>
    rw [prod_insert hv,sum_insert hv]
    have h := hf v
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
    nlinarith [mul_nonneg h (sum_nonneg (s := S) fun x _ => hf x)]

def tilt (d : ℕ) (c : ℝ) (G : Graph V) (x : ℝ) :=
  ∏ v, root c (d-deg G v) x

lemma tilt_pos (d : ℕ) (G : Graph V) (hc : 0 < c) (hc' : c ≤ 1/2) (hx : 0 ≤ x) :
    0 < tilt d c G x := prod_pos fun _ _ => root_pos hc hc' hx _

lemma tilt_lower (d : ℕ) (G : Graph V) (hc : 0 < c) (hc' : c ≤ 1/2) (hx : 0 ≤ x) :
    exp (-c * mass d 0 G x / (2*(1-c))) ≤ tilt d c G x := by
  have h := product_real (univ : Finset V)
    (fun _ => (exp_pos _).le) (fun v => root_lower hc hc' hx (d-deg G v))
  rw [← Real.exp_sum] at h
  simpa only [tilt,mass,Nat.sub_zero,div_eq_mul_inv,← sum_mul,← mul_sum] using h

lemma tilt_upper (d : ℕ) (G : Graph V) (hc : 0 < c) (hc' : c ≤ 1/2) (hx : 0 ≤ x) :
    tilt d c G x ≤ exp (-c * mass d 0 G x / 2) := by
  have h := product_real (univ : Finset V)
    (fun v => (root_pos hc hc' hx (d-deg G v)).le)
    (fun v => root_upper hc hc' hx (d-deg G v))
  rw [← Real.exp_sum] at h
  simpa only [tilt,mass,Nat.sub_zero,div_eq_mul_inv,← sum_mul,← mul_sum] using h

lemma tilt_change (s : Stage d i G) (hc : 0 < c) (hc' : c ≤ 1/2) (hx : 0 ≤ x) :
    tilt d c G x * (1 + ratio d G / 2 * ∑ v, increment c (d-deg G v) x) ≤
      tilt d c G (x+stepSize d G) := by
  let q (v : V) := ratio d G / 2 * increment c (d-deg G v) x
  have hq (v : V) : 0 ≤ q v :=
    mul_nonneg (div_nonneg (ratio_nonneg _ _) (by norm_num)) (increment_bound hc hc' hx _).1
  rw [mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (product_linear univ q hq)
    (tilt_pos _ _ hc hc' hx).le) ?_
  rw [tilt,← prod_mul_distrib]
  exact product_real univ (fun v => mul_nonneg (root_pos hc hc' hx _).le
    (add_nonneg zero_le_one (hq v))) (fun v => root_move hc hc' hx (ratio_nonneg _ _)
      s.ratio_small (step_eq _ _) _)

lemma tilt_link (hs : Simple G) {v w : V} (he : (v,w) ∈ options d univ G)
    (hc : 0 < c) (hc' : c ≤ 1/2) (hx : 0 ≤ x) :
    tilt d c (link G v w) x ≤ tilt d c G x *
      (1+(increment c (d-deg G v) x + increment c (d-deg G w) x)/2) := by
  let f (z : V) := √(1+increment c (d-deg G z) x)
  obtain ⟨_,_,hne,hmiss⟩ := mem_options.mp he
  have hmiss' := (mem_options.mp (flip_option hs he)).2.2.2
  have hp (z : V) :
      root c (d-deg (link G v w) z) x = root c (d-deg G z) x *
      (if z = v then f z else 1) * (if z = w then f z else 1) := by
    by_cases hz : z = v
    · subst z
      rw [deg_link hne hmiss,Nat.sub_add_eq,root_prev hc hc' hx]
      simp [f,hne]
    by_cases hz' : z = w
    · subst z
      rw [link_comm,deg_link hne.symm hmiss',Nat.sub_add_eq,root_prev hc hc' hx]
      simp [f,hne.symm]
    simp [deg_link_other G hz hz',hz,hz']
  have ht : tilt d c (link G v w) x = tilt d c G x * (f v * f w) := by
    rw [tilt,prod_congr rfl (fun z _ => hp z),prod_mul_distrib,prod_mul_distrib]
    simp [tilt,mul_assoc]
  rw [ht]
  exact mul_le_mul_of_nonneg_left
    (root_pair (increment_bound hc hc' hx _).1 (increment_bound hc hc' hx _).1)
    (tilt_pos _ _ hc hc' hx).le

lemma endpoint_upper (s : Stage d i G) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    (∑ p ∈ options d univ G, (f p.1 + f p.2)) ≤
      2 * #(active d univ G) * ∑ v, f v := by
  have h (v : V) : #(partners d univ G v) ≤ #(active d univ G) := card_filter_le _ _
  rw [endpoint_weight s,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ (active d univ G))
      (fun v _ _ => hf v)) (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (by exact_mod_cast h v) (hf v)

lemma tilt_step (s : Stage d i G) (hc : 0 < c) (hc' : c ≤ 1/2) (hx : 0 ≤ x) :
    (∑ p ∈ options d univ G, tilt d c (link G p.1 p.2) x) / #(options d univ G) ≤
      tilt d c G (x+stepSize d G) := by
  let f (v : V) := increment c (d-deg G v) x
  have hf (v : V) : 0 ≤ f v := (increment_bound hc hc' hx _).1
  have hsum :
      (∑ p ∈ options d univ G, tilt d c (link G p.1 p.2) x) ≤
        ∑ p ∈ options d univ G, tilt d c G x * (1+(f p.1 + f p.2)/2) :=
    sum_le_sum fun p hp => tilt_link s.valid.simple hp hc hc' hx
  refine le_trans ?_ (tilt_change s hc hc' hx)
  rw [div_le_iff₀ s.card_pos]
  refine hsum.trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,
    mul_assoc (tilt _ _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (tilt_pos _ _ hc hc' hx).le
  rw [ratio_eq]
  simp only [div_eq_mul_inv,← sum_mul]
  have hx0 := s.card_pos
  field_simp
  have hb := endpoint_upper s f hf
  unfold f at hb ⊢
  linarith

end LateClique
