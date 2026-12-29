module

public import SparseColours.ClassGrowth
public import SparseColours.Wedges
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

namespace Frame

variable (p : Frame V)
variable {r : ℕ} {x : Graph V} {u : V} {ε : ℝ}

def sizeAt (r : ℕ) (u : V) (x : Graph V) : ℕ :=
  if opt p.q x < r then 0 else if opt p.q x = r then (p.block x u).card else Fintype.card V

lemma sizeAt_le (r : ℕ) (u : V) (x : Graph V) :
    p.sizeAt r u x ≤ Fintype.card V := by
  unfold sizeAt
  split_ifs
  · exact Nat.zero_le _
  · exact card_le_univ _
  · exact le_rfl

lemma sizeAt_mono (r : ℕ) (u : V) : Monotone (p.sizeAt r u) := by
  intro x y hxy
  have hm := opt_mono p.q hxy
  have hh := (p.block x u).card_le_univ
  unfold sizeAt
  split_ifs <;> first | omega | exact card_le_card (p.block_mono u hxy (by omega))

def top (ε : ℝ) := Real.log ((ε+1)/ε)

lemma top_nn (hε : 0 < ε) : 0 ≤ top ε :=
  Real.log_nonneg ((one_le_div hε).mpr (by linarith))

def potential (r : ℕ) (u : V) (ε : ℝ) (x : Graph V) : ℝ :=
  Real.log ((ε * Fintype.card V + p.sizeAt r u x) / (ε * Fintype.card V))

include p in
lemma top_eq (hε : 0 < ε) :
    top ε = Real.log ((ε * Fintype.card V + Fintype.card V : ℝ) / (ε * Fintype.card V)) := by
  have hn := p.npos
  unfold top
  congr 1
  field_simp

lemma potential_nn (r : ℕ) (u : V) (hε : 0 < ε) (x : Graph V) :
    0 ≤ p.potential r u ε x :=
  Real.log_nonneg ((one_le_div (mul_pos hε p.npos)).mpr (by simp))

lemma potential_le (r : ℕ) (u : V) (hε : 0 < ε) (x : Graph V) :
    p.potential r u ε x ≤ top ε := by
  have he := mul_pos hε p.npos
  rw [p.top_eq hε]
  exact Real.log_le_log (div_pos (add_pos_of_pos_of_nonneg he (by positivity)) he)
    (div_le_div_of_nonneg_right (add_le_add_right (by exact_mod_cast p.sizeAt_le r u x) _) he.le)

lemma potential_eq (u : V) (hε : 0 < ε) (h : r < opt p.q x) :
    p.potential r u ε x = top ε := by
  rw [p.top_eq hε]
  simp [potential,sizeAt,not_lt.mpr h.le,h.ne']

def gap (r : ℕ) (u : V) (ε : ℝ) (x : Graph V) (e : Pair V) : ℝ :=
  p.potential r u ε (e ::ₘ x) - p.potential r u ε x

lemma gap_nn (r : ℕ) (u : V) (hε : 0 < ε) (x : Graph V) (e : Pair V) :
    0 ≤ p.gap r u ε x e := by
  have he := mul_pos hε p.npos
  have h := p.sizeAt_mono r u (Multiset.le_cons_self x e)
  exact sub_nonneg.mpr (Real.log_le_log
    (div_pos (add_pos_of_pos_of_nonneg he (by positivity)) he)
    (div_le_div_of_nonneg_right (add_le_add_right (by exact_mod_cast h) _) he.le))

def invSize (ε : ℝ) (x : Graph V) (u : V) (j : ℕ) : ℝ :=
  (ε * Fintype.card V + (p.block x u).card + j)⁻¹

lemma inv_nn (hε : 0 < ε) (x : Graph V) (u : V) (j : ℕ) :
    0 ≤ p.invSize ε x u j := by
  unfold invSize
  positivity

lemma inv_anti (hε : 0 < ε) (x : Graph V) (u : V) :
    Antitone (p.invSize ε x u) := by
  have hp := mul_pos hε p.npos
  intro i j hij
  unfold invSize
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by gcongr)

lemma inv_mul (hε : 0 < ε) (x : Graph V) (u : V) :
    Monotone fun j : ℕ => j * p.invSize ε x u j := by
  have hp := mul_pos hε p.npos
  intro i j hij
  simp only [invSize,← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ j by exact_mod_cast hij)
    (show 0 ≤ ε * Fintype.card V + (p.block x u).card by positivity)]


lemma log_step {a b c d : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : b + c ≤ d) :
    c * (a + b + c)⁻¹ ≤ Real.log ((a + d) / a) - Real.log ((a + b) / a) := by
  have hp : 0 < a+b := by positivity
  have hd : 0 < a+d := by linarith
  rw [Real.log_div hd.ne' ha.ne', Real.log_div hp.ne' ha.ne',sub_sub_sub_cancel_right]
  have hh := Real.one_sub_inv_le_log_of_pos (div_pos (show 0 < a+b+c by positivity) hp)
  rw [Real.log_div (by positivity) hp.ne',inv_div] at hh
  refine le_trans ?_ (hh.trans (sub_le_sub_right ?_ _))
  · rw [← div_eq_mul_inv]
    field_simp
    linarith
  · exact Real.log_le_log (by positivity) (by linarith)

lemma gap_bound (hε : 0 < ε) (hx : opt p.q x = r) (u : V) (e : Pair V)
    (A : Finset V) (hd : Disjoint (p.block x u) A)
    (hg : opt p.q (e ::ₘ x) = opt p.q x →
      (p.block x u).card + A.card ≤ (p.block (e ::ₘ x) u).card) :
    A.card * p.invSize ε x u A.card ≤ p.gap r u ε x e := by
  have h₁ : p.sizeAt r u x = (p.block x u).card := by simp [sizeAt,hx]
  have h₂ : (p.block x u).card + A.card ≤ p.sizeAt r u (e ::ₘ x) := by
    have hm := opt_mono p.q (Multiset.le_cons_self x e)
    rw [hx] at hm
    simp only [sizeAt,not_lt.mpr hm,ite_false]
    split
    · exact hg (by omega)
    · rw [← card_union_of_disjoint hd]
      exact card_le_univ _
  rw [gap,potential,potential,h₁]
  exact log_step (mul_pos hε p.npos) (by positivity) (by positivity) (by exact_mod_cast h₂)

def gain (ε : ℝ) (x : Graph V) (u i : V) : ℝ :=
  (p.alternatives x u i).card * p.invSize ε x u (p.alternatives x u i).card

lemma gain_nn (hε : 0 < ε) (x : Graph V) (u i : V) :
    0 ≤ p.gain ε x u i := mul_nonneg (by positivity) (p.inv_nn hε _ _ _)

lemma edge_sum (hε : 0 < ε) (hx : opt p.q x = r) (u : V) :
    (p.block x u).card * ∑ i, p.gain ε x u i ≤ ∑ e, p.gap r u ε x e := by
  let f (a i : V) := if a ∈ p.block x u then p.gain ε x u i else 0
  have hd (a : V) : f a a = 0 := by
    by_cases h : a ∈ p.block x u
    · simp [f,gain,p.alt_nil h]
    · simp only [f,ite_eq_right h]
  have hh := pair_total_diag f
  simp only [hd,sum_const_zero,add_zero] at hh
  calc
    _ = ∑ a, ∑ i, f a i := by
      simp [f,sum_ite_irrel,← sum_filter,block]
    _ ≤ _ := by
      rw [hh]
      apply sum_le_sum
      intro e _
      dsimp only [f]
      split
      · rename_i ha
        exact p.gap_bound hε hx u e _ (p.disjoint_alt _ _ _) (fun he => p.grows_one he ha)
      · exact p.gap_nn r u hε x e


lemma wedge_sum (hε : 0 < ε) (hx : opt p.q x = r) (u : V) :
    ∑ i, (p.alternatives x u i).card * p.gain ε x u i ≤
      4 * ∑ e, p.gap r u ε x e := by
  let R := p.alternatives x u
  let w := p.invSize ε x u
  let g (i k : V) := ((R i ∩ R k).card : ℝ) * w (R i ∩ R k).card
  have hw := weighted_wedges R w (p.alt_symm x u) (p.inv_nn hε x u)
    (p.inv_anti hε x u) (p.inv_mul hε x u)
  have hh := pair_total_diag g
  have hdiag : ∑ a, g a a ≤ ∑ e, p.gap r u ε x e := by
    refine le_trans ?_ (p.edge_sum hε hx u)
    have he (a : V) : g a a = p.gain ε x u a := by simp [g,gain,w,R]
    simp only [he]
    exact le_mul_of_one_le_left (sum_nonneg (fun _ _ => p.gain_nn hε _ _ _))
      (by exact_mod_cast p.size1 x u)
  have he : ∑ e : Pair V, g e.val.1 e.val.2 ≤ ∑ e, p.gap r u ε x e := by
    apply sum_le_sum
    intro e _
    exact p.gap_bound hε hx u e (R _ ∩ R _) ((p.disjoint_alt _ _ _).mono_right
      inter_subset_left) (fun hs => p.grows_two hs u)
  calc
    _ = ∑ i, ((R i).card : ℝ)^2 * w (R i).card := by simp [gain,w,R,sq,mul_assoc]
    _ ≤ 2 * ∑ i, ∑ k, g i k := hw
    _ ≤ _ := by rw [hh]; linarith only [hdiag,he]

/-- Extra numerator of the truncated probability on insertion at the root. -/
def bonus (ε : ℝ) (x : Graph V) (u i : V) :=
  2 * (((p.block x u).card:ℝ) + (p.alternatives x u i).card) * p.gain ε x u i

lemma bonus_nn (hε : 0 < ε) (x : Graph V) (u i : V) : 0 ≤ p.bonus ε x u i :=
  mul_nonneg (by positivity) (p.gain_nn hε x u i)

lemma bonus_sum (hε : 0 < ε) (hx : opt p.q x = r) (u : V) :
    ∑ i, p.bonus ε x u i ≤ 10 * ∑ e, p.gap r u ε x e := by
  simp only [bonus,mul_assoc,add_mul,sum_add_distrib,← mul_sum]
  linarith only [p.edge_sum hε hx u,p.wedge_sum hε hx u]

end Frame

end SparseColours.Occ
