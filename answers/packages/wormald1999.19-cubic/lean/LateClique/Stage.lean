module

public import LateClique.Poisson
public import LateClique.Attenuation

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V : Type} [Fintype V] {d b i M t : ℕ} {G : Graph V} {x y : ℝ}


/-- The index i counts pairs of units of remaining deficit, with either parity. -/
structure Stage (d i : ℕ) (G : Graph V) : Prop where
  degree : 1 ≤ d
  large : 100*d^2 ≤ i
  valid : Valid d univ G
  index : deficit d univ G / 2 = i

lemma Stage.pos (s : Stage d i G) : 0 < i := by
  have h := s.degree
  exact lt_of_lt_of_le (by positivity) s.large

lemma Stage.next (s : Stage d (i+1) G) (h : 100*d^2 ≤ i) {v w : V}
    (he : (v,w) ∈ options d univ G) : Stage d i (link G v w) := by
  refine ⟨s.degree,h,s.valid.link he,?_⟩
  have h0 := s.index
  have h1 := deficit_link s.valid.simple he
  omega

lemma Stage.denominator (s : Stage d i G) :
    (i:ℝ)^2 ≤ (d:ℝ)^2 * #(options d univ G) := by
  have hl : d^2 ≤ i := by have := s.large; omega
  have ha : 2*i ≤ d * #(active d univ G) := by
    have := s.index
    exact le_trans (by omega) (active_bounds _ _ _).2
  have hd : 0 < (d:ℝ) := by exact_mod_cast s.degree
  exact (quadratic_options hd (by exact_mod_cast hl) (a := #(active d univ G))
    (F := #(options d univ G)) (by exact_mod_cast ha)
    (by exact_mod_cast card_options_lower d univ G)).2

lemma Stage.card_pos (s : Stage d i G) : 0 < (#(options d univ G):ℝ) := by
  have := s.pos
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) s.denominator) (by positivity)

lemma Stage.live (s : Stage d i G) : (options d univ G).Nonempty :=
  Finset.card_pos.mp (by exact_mod_cast s.card_pos)

lemma ratio_nonneg (d : ℕ) (G : Graph V) : 0 ≤ ratio d G := by unfold ratio; positivity

lemma ratio_eq (d : ℕ) (G : Graph V) :
    ratio d G = 2 * (#(active d univ G):ℝ) / #(options d univ G) := by
  simp [ratio]

lemma step_eq (d : ℕ) (G : Graph V) :
    stepSize d G = ratio d G + 4 * (ratio d G)^2 := by simp [stepSize]

lemma step_nonneg (d : ℕ) (G : Graph V) : 0 ≤ stepSize d G := by
  rw [step_eq]
  have := ratio_nonneg d G
  positivity

lemma Stage.ratio_bound (s : Stage d i G) : ratio d G ≤ 6 * (d:ℝ)^2 / i := by
  have h := s.index
  have hi := s.pos
  have h1 : #(active d univ G) ≤ 3*i :=
    (active_bounds _ _ _).1.trans (by omega)
  have h2 : (#(active d univ G):ℝ) ≤ 3*i := by exact_mod_cast h1
  rw [ratio_eq,div_le_div_iff₀ s.card_pos (by positivity)]
  linarith [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg i),s.denominator]

lemma Stage.ratio_small (s : Stage d i G) : ratio d G ≤ 1/10 := by
  have := s.pos
  have hl : 100*(d:ℝ)^2 ≤ i := by exact_mod_cast s.large
  exact s.ratio_bound.trans (by field_simp; linarith [sq_nonneg (d:ℝ)])

lemma Stage.step_le (s : Stage d i G) : stepSize d G ≤ 2 * ratio d G := by
  rw [step_eq]
  nlinarith [ratio_nonneg d G,s.ratio_small]

lemma Stage.step_small (s : Stage d i G) : stepSize d G ≤ 1/2 := by
  linarith [s.step_le,s.ratio_small]

lemma Stage.cost (s : Stage d i G) :
    2 * (2*(d:ℝ) / #(options d univ G) + 8 * (ratio d G)^2) ≤
      600 * (d:ℝ)^4 / (i:ℝ)^2 := by
  have hi := s.pos
  have hD := s.card_pos
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast s.degree
  have h1 : 2 * (d:ℝ) / #(options d univ G) ≤ 2*(d:ℝ)^3 / (i:ℝ)^2 := by
    rw [div_le_div_iff₀ hD (by positivity)]
    linarith [mul_le_mul_of_nonneg_left s.denominator (Nat.cast_nonneg d)]
  have h2 := pow_le_pow_left₀ (ratio_nonneg d G) s.ratio_bound 2
  rw [div_pow] at h2
  calc
    _ ≤ 2 * (2*(d:ℝ)^3 / (i:ℝ)^2 + 8 * ((6*(d:ℝ)^2)^2 / (i:ℝ)^2)) := by gcongr
    _ ≤ _ := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (d:ℝ)^3),sq_nonneg ((d:ℝ)^2)]

lemma endpoint_weight (s : Stage d i G) (f : V → ℝ) :
    (∑ p ∈ options d univ G, (f p.1 + f p.2)) =
      2 * ∑ v ∈ active d univ G, (#(partners d univ G v):ℝ) * f v := by
  rw [sum_add_distrib,sum_option_snd s.valid.simple,sum_options,two_mul]
  simp only [sum_const,nsmul_eq_mul]

end LateClique
