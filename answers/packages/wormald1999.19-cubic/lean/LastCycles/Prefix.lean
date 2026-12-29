module

public import LastCycles.Thaw

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}
variable {T U : Stamps V y}
  {b c : Graph V → Stamps V y → ℝ}


def increasing (f : Graph V → ℝ) : Prop :=
  ∀ G J, (∀ a b, G a b → J a b) → f G ≤ f J

variable {f g : Graph V → ℝ} {S : ℝ}

lemma run_lower (h : increasing f) (d i : ℕ) (G : Graph V) :
    f G ≤ run d f i G := by
  induction i generalizing G with
  | zero => exact le_rfl
  | succ i ih =>
    rw [run]
    split
    · rename_i he
      have hp : 0 < (#(options d univ G):ℝ) := by exact_mod_cast card_pos.mpr he
      rw [le_div_iff₀ hp,mul_comm _ (#(options d univ G):ℝ),← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun p _ =>
        (h G (link G p.1 p.2) (fun _ _ hg => Or.inl hg)).trans (ih _)
    exact ih G

lemma runTo_lower (h : increasing f) (d i : ℕ) (G : Graph V) (S x : ℝ) :
    f G ≤ runTo d f S i G x := by
  induction i generalizing G x with
  | zero => exact le_rfl
  | succ i ih =>
    rw [runTo]
    split
    · rename_i he
      have hp : 0 < (#(options d univ G):ℝ) := by exact_mod_cast card_pos.mpr he.1
      rw [le_div_iff₀ hp,mul_comm _ (#(options d univ G):ℝ),← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun p _ =>
        (h G (link G p.1 p.2) (fun _ _ hg => Or.inl hg)).trans (ih _ _)
    exact le_rfl

lemma runTo_upper (h : increasing f) (d i : ℕ) (G : Graph V) (S x : ℝ) :
    runTo d f S i G x ≤ run d f i G := by
  induction i generalizing G x with
  | zero => exact le_rfl
  | succ i ih =>
    rw [runTo]
    split
    · rename_i he
      rw [run,ite_eq_left he.1]
      exact div_le_div_of_nonneg_right (sum_le_sum fun p _ => ih _ _) (by positivity)
    exact run_lower h _ _ _

lemma runTo_plus (d i : ℕ) (f g : Graph V → ℝ) (G : Graph V) (S x : ℝ) :
    runTo d (fun J => f J + g J) S i G x =
      runTo d f S i G x + runTo d g S i G x := by
  induction i generalizing G x with
  | zero => rfl
  | succ i ih =>
    simp only [runTo,ih,sum_add_distrib,add_div]
    split <;> rfl

lemma runTo_scale (d i : ℕ) (c : ℝ) (f : Graph V → ℝ) (G : Graph V) (S x : ℝ) :
    runTo d (fun J => c * f J) S i G x = c * runTo d f S i G x := by
  induction i generalizing G x with
  | zero => rfl
  | succ i ih =>
    simp only [runTo,ih,← mul_sum,mul_div_assoc]
    split <;> rfl

lemma cycles_increasing (l r : ℕ) : increasing (fun J : Graph V => cycles l J ^ r) :=
  fun G _ h => pow_le_pow_left₀ (cycles_nonneg l G) (cycles_mono l h) r

lemma early_nonneg (d l r n : ℕ) (S : ℝ) : 0 ≤ earlyMoment d l r n S :=
  (pow_nonneg (cycles_nonneg _ _) _).trans (runTo_lower (cycles_increasing _ _) _ _ _ _ _)

lemma early_le (d l r n : ℕ) (S : ℝ) :
    earlyMoment d l r n S ≤ finalMoment d l r n :=
  runTo_upper (cycles_increasing l r) _ _ _ _ _

lemma runTo_fixed (f : Graph V → ℝ) (d t : ℕ) (G : Graph V) (hx : S ≤ x) :
    runTo d f S t G x = f G := by
  cases t <;> simp [runTo,not_lt.mpr hx]

omit [Fintype V] in
lemma prior_unstamped (mt : Marked G T x) {S : ℕ} (hs : S ≤ y)
    (J : Graph V) (a b : V) (h : prior J T S a b) : G a b := by
  by_contra he
  have hz := h.2
  rw [mt.future _ _ he] at hz
  exact (not_lt.mpr hs) hz

lemma prior_final (mt : Marked G T x) {S : ℕ} (hs : S ≤ y)
    (d l t : ℕ) :
    run d (fun J => cycles l (prior J T S)) t G ≤ cycles l (prior G T S) := by
  have he (J : Graph V) : cycles l (prior J T S) ≤ cycles l (prior G T S) :=
    cycles_mono l fun a b h => ⟨prior_unstamped mt hs J a b h,h.2⟩
  simpa only [run_const] using run_mono he d t G

omit [Fintype V] in
lemma prior_interval {S : ℕ} (hs : S ≤ y) (hx : S ≤ x)
    (v w a b : V) (hb : prior (link G v w) (write T x v w) S a b) :
    prior G T S a b := by
  have he := hb.2
  rw [write] at he
  split at he
  · exact (not_lt.mpr (le_min hs (Nat.le_floor hx))) he |>.elim
  rename_i h
  exact ⟨hb.1.resolve_right h,he⟩

lemma prior_late (s : Stage d (I+t) G) (hI : 100*d^2 ≤ I)
    (mt : Marked G T x) {S : ℕ} (hs : S ≤ y) (hx : S ≤ x) (l : ℕ) :
    traced d I (fun J U => cycles l (prior J U S)) t G T x ≤
      cycles l (prior G T S) := by
  induction t generalizing G T x with
  | zero =>
    rw [traced]
    split
    · exact prior_final mt hs _ _ _
    exact le_rfl
  | succ t ih =>
    rw [traced]
    split
    · exact prior_final mt hs _ _ _
    split
    · rw [div_le_iff₀ s.card_pos,mul_comm _ (#(options d univ G):ℝ),
        ← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      rintro ⟨v,w⟩ hp
      have hx0 := (Nat.cast_nonneg _).trans hx
      refine (ih (s.next (hI.trans (Nat.le_add_right I t)) hp)
        (mt.next hx0 d v w) (hx.trans (le_add_of_nonneg_right (step_nonneg _ _)))).trans ?_
      exact cycles_mono l (prior_interval hs hx _ _)
    exact le_rfl

lemma prior_prefix (s : Stage d (I+t) G) (hI : 100*d^2 ≤ I)
    (mt : Marked G T x) {S : ℕ} (hs : S ≤ y) (hx : 0 ≤ x) (l : ℕ) :
    traced d I (fun J U => cycles l (prior J U S)) t G T x ≤
      runTo d (cycles l) S (I+t) G x := by
  have hm : increasing (cycles l (V:=V)) := fun _ _ => cycles_mono l
  have hu (J : Graph V) (U : Stamps V y) (i : ℕ) (z : ℝ) :
      cycles l (prior J U S) ≤ runTo d (cycles l) S i J z :=
    (cycles_mono l (fun _ _ h => h.1)).trans (runTo_lower hm d i J S z)
  induction t generalizing G T x
  all_goals
    by_cases he : S ≤ x
    · exact (prior_late s hI mt hs he l).trans (hu _ _ _ _)
    have hy : ¬(y:ℝ) ≤ x := fun h => he ((Nat.cast_le.mpr hs).trans h)
    rw [traced,ite_eq_right hy]
  · exact hu _ _ _ _
  · rename_i t ih
    split
    · rw [Nat.add_succ,runTo,ite_eq_left ⟨s.live,lt_of_not_ge he⟩]
      apply div_le_div_of_nonneg_right _ s.card_pos.le
      apply sum_le_sum
      rintro ⟨v,w⟩ hp
      exact ih (s.next (hI.trans (Nat.le_add_right I t)) hp)
        (mt.next hx d v w) (add_nonneg hx (step_nonneg _ _))
    exact hu _ _ _ _

end LastCycles
