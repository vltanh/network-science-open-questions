module

public import LateClique.Stage

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V : Type} [Fintype V] {d b i M t : ℕ} {G : Graph V} {x y : ℝ}


lemma residual_link (hs : Simple G) {v w : V} (he : (v,w) ∈ options d univ G)
    (b : ℕ) (x : ℝ) :
    mass d b (link G v w) x = mass d b G x -
      ((poisson (d-deg G v-b) x - poisson (d-deg G v-b-1) x) +
       (poisson (d-deg G w-b) x - poisson (d-deg G w-b-1) x)) := by
  let f (z : V) := poisson (d-deg (link G v w) z-b) x
  let g (z : V) := poisson (d-deg G z-b) x
  obtain ⟨_,_,hne,hmiss⟩ := mem_options.mp he
  have hmiss' := (mem_options.mp (flip_option hs he)).2.2.2
  have hleft : f v = poisson (d-deg G v-b-1) x := by
    unfold f
    rw [deg_link hne hmiss]
    congr 1
    omega
  have hright : f w = poisson (d-deg G w-b-1) x := by
    unfold f
    rw [link_comm,deg_link hne.symm hmiss']
    congr 1
    omega
  change (∑ z, f z) = (∑ z, g z) - ((g v - _) + (g w - _))
  have hfg (z) (hz : z ≠ v) (hz' : z ≠ w) : f z = g z := by
    simp only [f,g,deg_link_other G hz hz']
  rw [endpoint_sum f g (mem_univ _) (mem_univ _) hne hfg,
    endpoint_sum g g (mem_univ _) (mem_univ _) hne (fun _ _ _ => rfl),hleft,hright]
  ring

lemma mass_active (d b : ℕ) (G : Graph V) (x : ℝ) :
    mass d b G x = ∑ v ∈ active d univ G, poisson (d-deg G v-b) x := by
  unfold mass
  symm
  refine sum_subset (subset_univ _) ?_
  intro v _ hv
  have h : d ≤ deg G v := by simpa using hv
  simp [Nat.sub_eq_zero_of_le h]

lemma mass_nonneg (d b : ℕ) (G : Graph V) (hx : 0 ≤ x) :
    0 ≤ mass d b G x := sum_nonneg fun _ _ => poisson_nonneg _ hx

lemma mass_empty (V : Type) [Fintype V] (d b : ℕ) (T : ℝ) :
    mass d b (emptyGraph : Graph V) T = Fintype.card V * poisson (d-b) T := by
  simp [mass]

lemma average_mass (s : Stage d i G) (x : ℝ) (b : ℕ) :
    (∑ p ∈ options d univ G, mass d b (link G p.1 p.2) x) / #(options d univ G) =
      ∑ v ∈ active d univ G, (poisson (d-deg G v-b) x -
        (2*(#(partners d univ G v):ℝ) / #(options d univ G)) *
        (poisson (d-deg G v-b) x - poisson (d-deg G v-b-1) x)) := by
  let f (v : V) := poisson (d-deg G v-b) x - poisson (d-deg G v-b-1) x
  rw [sum_congr rfl (fun p hp => residual_link s.valid.simple
    (show (p.1,p.2) ∈ options d univ G from hp) b x),sum_sub_distrib,
    endpoint_weight s f,sum_const,nsmul_eq_mul,sub_div,
    mul_div_cancel_left₀ _ s.card_pos.ne',mass_active,sum_sub_distrib]
  congr 1
  simp only [div_eq_mul_inv,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by unfold f; ring

lemma mass_term {x h q r e : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (hh' : h ≤ 1/2)
    (hr : 0 ≤ r) (hb : 0 ≤ e) (hq : r - e ≤ q) (hs : h = r+4*r^2) (hr' : h ≤ 2*r)
    (l : ℕ) :
    poisson l x - q*(poisson l x - poisson (l-1) x) ≤
      (1 + 2*(e+8*r^2))*poisson l (x+h) := by
  let a := poisson l x
  let b := poisson (l-1) x
  have ha : 0 ≤ a := poisson_nonneg _ hx
  have hv : 0 ≤ b := poisson_nonneg _ hx
  have hba : b ≤ a := poisson_mono _ hx
  have h1 := poisson_lower_step l hx hh
  have h2 : 1-h ≤ exp (-h) := by linarith [Real.add_one_le_exp (-h)]
  have h3 : (1-h)*(a+h*b) ≤ poisson l (x+h) :=
    (mul_le_mul_of_nonneg_right h2 (by positivity)).trans h1
  have h4 : a ≤ 2*poisson l (x+h) := by
    nlinarith [mul_le_mul_of_nonneg_right hh' ha,mul_nonneg
      (show 0 ≤ 1-h by linarith) (mul_nonneg hh hv)]
  have h5 : a-q*(a-b) ≤ poisson l (x+h) + (e+8*r^2)*a := by
    have h6 : h-q ≤ e+4*r^2 := by linarith
    have h7 : h^2 ≤ 4*r^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right h6 (sub_nonneg.mpr hba),
      mul_le_mul_of_nonneg_right h7 hv,mul_le_mul_of_nonneg_left hba (by positivity : 0 ≤ 4*r^2),
      mul_nonneg (show 0 ≤ e+4*r^2 by positivity) hv]
  exact h5.trans (by linarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ e+8*r^2)])

lemma mass_step (s : Stage d i G) (hx : 0 ≤ x) (b : ℕ) :
    (∑ p ∈ options d univ G, mass d b (link G p.1 p.2) x) / #(options d univ G) ≤
      (1 + 600*(d:ℝ)^4/(i:ℝ)^2) * mass d b G (x+stepSize d G) := by
  rw [average_mass s,mass_active,mul_sum]
  refine sum_le_sum ?_
  intro v hv
  have hq :
      ratio d G - 2*(d:ℝ) / #(options d univ G) ≤
      2*(#(partners d univ G v):ℝ) / #(options d univ G) := by
    rw [ratio_eq,← sub_div]
    apply div_le_div_of_nonneg_right _ s.card_pos.le
    have hp : (#(active d univ G):ℝ) ≤ #(partners d univ G v)+ (d:ℝ) :=
      by exact_mod_cast card_partners hv
    linarith
  refine le_trans (mass_term hx (step_nonneg d G) s.step_small (ratio_nonneg d G)
    (by positivity) hq (step_eq d G) s.step_le _) ?_
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl s.cost)
    (poisson_nonneg _ (add_nonneg hx (step_nonneg _ _)))

end LateClique
