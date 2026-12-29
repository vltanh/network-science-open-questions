module

public import LastCycles.Charges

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

abbrev sizeR (V : Type) [Fintype V] : ℝ := Fintype.card V

def avail (d : ℕ) (G : Graph V) : ℝ := #(active d univ G)

def rate (d : ℕ) (G : Graph V) : ℝ := (#(options d univ G) * stepSize d G)⁻¹

def window (d k : ℕ) : ℝ := 12*(d:ℝ)^2*k

structure Bulk (d i : ℕ) (m : ℝ) (G : Graph V) : Prop extends Stage d i G where
  one : 1 ≤ m
  scale : 1 ≤ sizeR V
  lower : 1 ≤ stepSize d G * sizeR V
  upper : stepSize d G * sizeR V ≤ m
  rare : 2 * rate d G * sizeR V ≤ m

lemma avail_le (d : ℕ) (G : Graph V) : avail d G ≤ sizeR V := by
  unfold avail sizeR
  exact_mod_cast (card_filter_le _ _).trans (card_univ (α:=V)).le

lemma active_low (s : Stage d i G) : (i:ℝ) ≤ (d:ℝ) * avail d G := by
  have h := (active_bounds d univ G).2
  have := s.index
  unfold avail
  exact_mod_cast (show i ≤ d * #(active d univ G) by omega)

lemma avail_pos (s : Stage d i G) : 0 < avail d G :=
  pos_of_mul_pos_right (lt_of_lt_of_le (by exact_mod_cast s.pos) (active_low s)) (by positivity)

lemma ratio_pos (s : Stage d i G) : 0 < ratio d G := by
  rw [ratio_eq]
  exact div_pos (mul_pos (by norm_num) (avail_pos s)) s.card_pos

lemma ratio_le_step (d : ℕ) (G : Graph V) : ratio d G ≤ stepSize d G :=
  by rw [step_eq]; exact le_add_of_nonneg_right (by positivity)

lemma bulk_step_pos (s : Stage d i G) : 0 < stepSize d G :=
  (ratio_pos s).trans_le (ratio_le_step d G)

lemma rate_pos_of_stage (s : Stage d i G) : 0 < rate d G :=
  inv_pos.mpr (mul_pos s.card_pos (bulk_step_pos s))

lemma rate_eq (s : Stage d i G) :
    2 * rate d G * avail d G * stepSize d G = ratio d G := by
  have ht := bulk_step_pos s
  have hc := s.card_pos
  rw [rate,avail,ratio_eq]
  field_simp

lemma rate_le (s : Stage d i G) : 2 * rate d G * avail d G ≤ 1 := by
  apply le_of_mul_le_mul_right _ (bulk_step_pos s)
  rw [rate_eq s,one_mul]
  exact ratio_le_step _ _

lemma rate_ge (s : Stage d i G) : 1 - 2 * rate d G * avail d G ≤ 4*stepSize d G := by
  apply le_of_mul_le_mul_right _ (bulk_step_pos s)
  rw [sub_mul,rate_eq s,one_mul]
  linarith [step_eq d G,pow_le_pow_left₀ (ratio_nonneg d G) (ratio_le_step d G) 2]

lemma window_one (hd : 1 ≤ d) (hk : 1 ≤ k) : 1 ≤ window d k := by
  unfold window
  refine one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ ?_)) ?_
  · exact_mod_cast hd
  exact_mod_cast hk

lemma bulk_stage (s : Stage d i G) (hk : 1 ≤ k) (hn : Fintype.card V ≤ k*i) :
    Bulk d i (window d k) G := by
  have hi : 0 < (i:ℝ) := by exact_mod_cast s.pos
  have ha := avail_pos s
  have hs := ha.trans_le (avail_le d G)
  have he : sizeR V ≤ (k:ℝ)*i := by unfold sizeR; exact_mod_cast hn
  have he' := active_low s
  have hr := rate_pos_of_stage s
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast s.degree
  refine ⟨s,window_one s.degree hk,?_,?_,?_,?_⟩
  · unfold sizeR at hs ⊢
    exact_mod_cast (show 1 ≤ Fintype.card V by exact_mod_cast hs)
  · refine le_trans ?_ (mul_le_mul (ratio_le_step d G) (avail_le d G)
      ha.le (step_nonneg d G))
    have ho : (#(options d univ G):ℝ) ≤ avail d G ^ 2 := by
      unfold avail; exact_mod_cast card_options_upper d univ G
    rw [ratio_eq,div_mul_eq_mul_div,le_div_iff₀ s.card_pos,one_mul]
    change _ ≤ 2 * avail d G * avail d G
    linarith [sq_nonneg (avail d G)]
  · unfold window
    refine le_trans (mul_le_mul
      (s.step_le.trans (mul_le_mul_of_nonneg_left s.ratio_bound (by norm_num))) he
      hs.le (by positivity)) ?_
    exact le_of_eq (by field_simp; ring)
  unfold window
  have hu := he.trans (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg k))
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*rate d G)).trans ?_
  have hb := mul_le_mul_of_nonneg_left (rate_le s) (by positivity : 0 ≤ (d:ℝ)*k)
  linarith [mul_le_mul_of_nonneg_right (show (d:ℝ) ≤ 12*(d:ℝ)^2 by nlinarith)
    (Nat.cast_nonneg k)]

lemma Bulk.size (s : Bulk d i m G) : 0 < sizeR V := zero_lt_one.trans_le s.scale
lemma Bulk.step (s : Bulk d i m G) : 0 < stepSize d G := bulk_step_pos s.toStage
lemma Bulk.posRate (s : Bulk d i m G) : 0 < rate d G := rate_pos_of_stage s.toStage
lemma Bulk.posM (s : Bulk d i m G) : 0 < m := zero_lt_one.trans_le s.one

lemma Bulk.rare_step (s : Bulk d i m G) : 2 * rate d G ≤ m*stepSize d G := by
  apply le_of_mul_le_mul_right _ s.size
  rw [mul_assoc m]
  exact s.rare.trans (le_mul_of_one_le_right s.posM.le s.lower)

lemma Bulk.step_small_of (s : Bulk d i m G) (hn : m ≤ η * sizeR V) :
    stepSize d G ≤ η :=
  le_of_mul_le_mul_right (s.upper.trans hn) s.size

end LastCycles
