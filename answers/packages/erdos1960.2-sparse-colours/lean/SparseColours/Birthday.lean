module

public import SparseColours.Extension

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

variable {Γ L : ℕ}

lemma cap_size (hn : 2 ≤ Fintype.card V) (hL : L ≤ Γ * Fintype.card V) :
    (L:ℝ)^2 ≤ 4 * (Γ:ℝ)^2 * lengthAll V := by
  have hh : (L:ℝ) ≤ Γ * (Fintype.card V:ℝ) := by exact_mod_cast hL
  have hn' : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  refine (pow_le_pow_left₀ (by positivity) hh 2).trans ?_
  rw [lengthAll,Nat.cast_choose_two]
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg (Fintype.card V))) (sq_nonneg (Γ:ℝ))]

def words (V : Type) [Fintype V] (L : ℕ) : ℝ := Fintype.card (Fin L → Pair V)
def allowed (V : Type) [Fintype V] (L : ℕ) : ℝ := Fintype.card (Fresh V L)

lemma allowed_pos (hL : L ≤ lengthAll V) : 0 < allowed V L :=
  Nat.cast_pos.mpr (fresh_pos hL)

lemma words_pos (hn : 2 ≤ Fintype.card V) (L : ℕ) : 0 < words V L := by
  have := pair_nonempty hn
  exact Nat.cast_pos.mpr Fintype.card_pos

lemma allowed_succ (hL : L ≤ lengthAll V) :
    allowed V (L+1) = allowed V L * (2 * lengthAll V - 2 * (L:ℝ)) := by
  simp only [allowed,fresh_step,Nat.cast_mul,Nat.cast_sub (Nat.mul_le_mul_left 2 hL),
    Nat.cast_ofNat]

lemma words_succ (V : Type) [Fintype V] (L : ℕ) :
    words V (L+1) = words V L * (2 * lengthAll V : ℝ) := by
  simp only [words,Fintype.card_fun,Fintype.card_fin,pair_twice,Nat.cast_pow,Nat.cast_mul,
    Nat.cast_ofNat,pow_succ]

lemma blocks_count (V : Type) [Fintype V] (L : ℕ) (hL : L ≤ lengthAll V) :
    words V L * (L.factorial:ℝ) ≤ (L:ℝ)^L * allowed V L := by
  have step (m : ℕ) (hm : m ≤ L) :
      words V m * L.factorial ≤ (L:ℝ)^m * allowed V m * (L-m).factorial := by
    induction m with
    | zero => simp [words,allowed,fresh_empty]
    | succ m ih =>
      have hl : m ≤ L := by omega
      have hh := ih hl
      have he : ((L-m).factorial:ℝ) = ((L:ℝ)-m) * (L-(m+1)).factorial := by
        conv => lhs; rw [show L-m = L-(m+1)+1 by omega, Nat.factorial_succ]
        rw [Nat.cast_mul,← Nat.cast_sub hl, show L-(m+1)+1 = L-m by omega]
      rw [he] at hh
      rw [allowed_succ (hl.trans hL),words_succ,pow_succ]
      have h₀ : 0 ≤ allowed V m := (allowed_pos (hl.trans hL)).le
      have ha : (L:ℝ) ≤ lengthAll V := by exact_mod_cast hL
      have hb : ((L:ℝ)-m)*(2 * lengthAll V) ≤
          L * ((2:ℝ)*lengthAll V - 2*m) := by
        linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg m)]
      linarith only [mul_le_mul_of_nonneg_right hh
        (by positivity : (0:ℝ) ≤ 2 * lengthAll V),
        mul_le_mul_of_nonneg_right hb (by positivity :
          0 ≤ (L:ℝ)^m * allowed V m * (L-(m+1)).factorial)]
  simpa using step L le_rfl

lemma count_full (hL : L ≤ lengthAll V) :
    words V L ≤ Real.exp (L:ℝ) * allowed V L := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (L.factorial:ℝ))
  refine (blocks_count V L hL).trans ?_
  rw [mul_right_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (by positivity)).mp
      (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg L) L)) (allowed_pos hL).le


lemma count_short (hn : 2 ≤ Fintype.card V) (hL : 2*L ≤ lengthAll V) :
    words V L ≤ Real.exp (2*(L:ℝ)^2/lengthAll V) * allowed V L := by
  let T : ℝ := lengthAll V
  have ht : 0 < T := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hs : 2*(L:ℝ) ≤ T := by unfold T; exact_mod_cast hL
  have hb : 2*T ≤ Real.exp (2*L/T) * (2*T-2*L) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _)
      (by linarith only [ht,hs] : 0 ≤ 2*T-2*L))
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg L)]
  have step (m : ℕ) (hm : m ≤ L) :
      words V m ≤ Real.exp (2*L/T) ^ m * allowed V m := by
    induction m with
    | zero => simp [words,allowed,fresh_empty]
    | succ m ih =>
      have hl : m ≤ L := by omega
      have hm' : m ≤ lengthAll V := by omega
      have hs' : (m:ℝ) ≤ L := by exact_mod_cast hl
      have hstep := hb.trans (mul_le_mul_of_nonneg_left
        (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hs' (by norm_num : (0:ℝ) ≤ 2)))
        (Real.exp_pos _).le)
      rw [words_succ,allowed_succ hm',pow_succ]
      exact (mul_le_mul (ih hl) hstep (by positivity)
        (mul_nonneg (by positivity) (allowed_pos hm').le)).trans_eq (by unfold T; ring)
  have hh := step L le_rfl
  rw [← Real.exp_natCast_mul,show (L:ℝ) * (2*L/T) = 2*(L:ℝ)^2/lengthAll V by unfold T; ring] at hh
  exact hh

def penalty (Γ : ℕ) := Real.exp (8*(Γ:ℝ)^2)

lemma birthday (hn : 2 ≤ Fintype.card V) (hl : L ≤ Γ * Fintype.card V)
    (hL : L ≤ lengthAll V) : words V L ≤ penalty Γ * allowed V L := by
  have he := cap_size hn hl
  by_cases h : 2*L ≤ lengthAll V
  · refine (count_short hn h).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (allowed_pos hL).le)
    rw [div_le_iff₀ (Nat.cast_pos.mpr (show 0 < lengthAll V from Nat.choose_pos hn))]
    linarith only [he]
  · refine (count_full hL).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (allowed_pos hL).le)
    have hh : (lengthAll V:ℝ) ≤ 2 * L := by
      exact_mod_cast (lt_of_not_ge h).le
    have h₀ : 0 < (L:ℝ) := by exact_mod_cast show 0 < L by omega
    apply le_of_mul_le_mul_right _ h₀
    linarith only [he,mul_le_mul_of_nonneg_left hh (sq_nonneg (Γ:ℝ))]

lemma restrict_sum {A : Type} [Fintype A] (b : A → Prop) [DecidablePred b] {f : A → ℝ}
    (hf : ∀ a, 0 ≤ f a) : ∑ a : Subtype b, f a ≤ ∑ a, f a := by
  rw [← Fintype.sum_subtype_add_sum_subtype b f]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hf _)

lemma fresh_avg (hn : 2 ≤ Fintype.card V) (hl : L ≤ Γ * Fintype.card V)
    (hL : L ≤ lengthAll V) {f : (Fin L → Pair V) → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    avg (fun ω : Fresh V L => f ω.val) ≤ penalty Γ * avg f := by
  have he := birthday hn hl hL
  change (allowed V L)⁻¹ * _ ≤ penalty Γ * ((words V L)⁻¹ * _)
  rw [← mul_assoc]
  refine mul_le_mul ?_ (restrict_sum _ hf) (sum_nonneg fun _ _ => hf _)
    (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (words_pos hn _).le))
  rw [← div_eq_mul_inv,le_div_iff₀ (words_pos hn _)]
  exact (inv_mul_le_iff₀ (allowed_pos hL)).mpr (by rw [mul_comm]; exact he)

theorem simple_occupation (Γ : ℕ) :
    ∃ t B : ℝ, 0 < t ∧ 0 < B ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      L ≤ (Fintype.card V).choose 2 →
      avg (fun ω : Fresh V L => Real.exp (t * total (activity q r) 0 ω.val)) ≤ B := by
  obtain ⟨t,ht,h⟩ := exponential_occupation Γ
  have hp : 0 < penalty Γ := Real.exp_pos _
  refine ⟨t,penalty Γ * 2,ht,by positivity,?_⟩
  intro V _ hn q _ hq r L hl hL
  exact (fresh_avg hn hl hL (fun _ => (Real.exp_pos _).le)).trans
    (mul_le_mul_of_nonneg_left (h hn q hq r L hl) hp.le)

end SparseColours.Occ
