module

public import SparseColours.SlopeCompare

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ.Slope

open Filter Topology
open Real (sqrt exp)

variable {n q : ℕ}

def paint (c d : Side n → Fin q) (j : Fin q) : Whole n → Fin q :=
  Sum.elim c (fun u => d u + j) ∘ (halves n).symm

lemma paint_left (c d : Side n → Fin q) (j : Fin q) (u : Side n) :
    paint c d j (left (halves n) u) = c u := by simp [paint,left]

lemma paint_right (c d : Side n → Fin q) (j : Fin q) (u : Side n) :
    paint c d j (right (halves n) u) = d u + j := by simp [paint,right]

lemma cost_shift [NeZero q] (y : Graph (Side n)) (d : Side n → Fin q) (j : Fin q) :
    cost q y (fun v => d v + j) = cost q y d := by
  induction y using Multiset.induction_on with
  | empty => simp [cost]
  | cons e y ih => simp only [cost_cons,add_right_cancel_iff,ih]

lemma shift_sum [NeZero q] (c d : Side n → Fin q) (z : Multiset (Between n)) :
    (∑ j : Fin q, cost q (z.map join) (paint c d j)) = z.card := by
  induction z using Multiset.induction_on with
  | empty => simp [cost]
  | cons a z ih =>
    simp only [Multiset.map_cons,Multiset.card_cons,cost_cons,sum_add_distrib,ih]
    have he (j : Fin q) : paint c d j (join a).val.1 = paint c d j (join a).val.2 ↔
        c a.1 - d a.2 = j := by
      rw [sub_eq_iff_eq_add']
      exact (paint_left c d j a.1).congr (paint_right c d j a.2)
    simp [he,add_comm]

variable (q : ℕ) [NeZero q]

lemma shift_bound (w : State n) :
    q * opt q (whole w) ≤ q * (opt q w.x + opt q w.y) + w.z.card := by
  obtain ⟨c,hc⟩ := exists_opt q w.x
  obtain ⟨d,hd⟩ := exists_opt q w.y
  have hu (j : Fin q) : opt q (whole w) ≤
      (opt q w.x + opt q w.y) + cost q (w.z.map join) (paint c d j) := by
    refine (opt_le q (whole w) (paint c d j)).trans_eq ?_
    rw [whole,cost_plus,merge,cost_plus,cost_lift,cost_lift,
      show paint c d j ∘ left (halves n) = c by exact funext (paint_left c d j),
      show paint c d j ∘ right (halves n) = (fun v => d v + j) by exact funext (paint_right c d j),
      cost_shift,hc,hd]
  simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,shift_sum,mul_add]
    using sum_le_sum (s:=univ) (fun j _ => hu j)


def dLeft (w : State n) (u : Side n) := degree (incident (left (halves n) u)) (whole w)
def dRight (w : State n) (v : Side n) := degree (incident (right (halves n) v)) (whole w)

def high (w : State n) (e : Between n) : Prop := q ≤ dLeft w e.1 ∧ q ≤ dRight w e.2

/-- Number of occurrences joining opposite parts whose endpoints
both have degree at least q. -/
def survivors (w : State n) : ℝ :=
  (w.z.map (fun e => if high q w e then (1:ℝ) else 0)).sum

omit [NeZero q] in
lemma high_mono {w w' : State n} {e : Between n} (h : whole w ≤ whole w') (he : high q w e) :
    high q w' e :=
  ⟨he.1.trans (Multiset.card_le_card (Multiset.filter_le_filter _ h)),
   he.2.trans (Multiset.card_le_card (Multiset.filter_le_filter _ h))⟩

omit [NeZero q] in
lemma survivors_grow (w : State n) (e : Between n) :
    survivors q w ≤ survivors q (put w (.inr (.inr e))) := by
  let w' := put w (.inr (.inr e))
  have hg : whole w ≤ whole w' := by
    unfold w'
    rw [whole_put]
    exact Multiset.le_cons_self _ _
  change _ ≤ ((e ::ₘ w.z).map (fun b => if high q w' b then (1:ℝ) else 0)).sum
  rw [Multiset.map_cons,Multiset.sum_cons]
  refine le_add_of_nonneg_of_le (by split <;> norm_num) (Multiset.sum_map_le_sum_map _ _ ?_)
  intro a _
  by_cases ha : high q w a
  · rw [ite_eq_left ha,ite_eq_left (high_mono q hg ha)]
  · rw [ite_eq_right ha]
    split <;> norm_num

omit [NeZero q] in
lemma survivors_all (w : State n) (h : ∀ e ∈ w.z, high q w e) :
    survivors q w = w.z.card := by
  unfold survivors
  rw [Multiset.map_congr (g:=fun _ => (1:ℝ)) rfl (fun e he => ite_eq_left (h e he))]
  simp



lemma free_edge {V : Type} [Fintype V] (g : Graph V) (e : Pair V) (u : V)
    (hu : incident u e = true) (hd : degree (incident u) (e ::ₘ g) < q) :
    value q (e ::ₘ g) ≤ value q g := by
  unfold value
  rw [peel_one q _ u hd,Nat.cast_le]
  apply opt_mono
  unfold dropAt
  rw [Multiset.filter_cons_of_neg g (not_not.mpr hu)]
  exact Multiset.filter_le _ _

lemma free_between (w : State n) (e : Between n) (h : ¬ high q (put w (.inr (.inr e))) e) :
    value q (whole (put w (.inr (.inr e)))) ≤ value q (whole w) := by
  unfold high dLeft dRight at h
  rw [whole_put] at h ⊢
  by_cases hu : q ≤ degree (incident (left (halves n) e.1)) (join e ::ₘ whole w)
  · exact free_edge q _ (join e) (right (halves n) e.2) ((incident_iff _ _).mpr (.inr rfl))
      (lt_of_not_ge fun hv => h ⟨hu,hv⟩)
  · exact free_edge q _ (join e) (left (halves n) e.1) ((incident_iff _ _).mpr (.inl rfl))
      (lt_of_not_ge hu)

/-- Peel the low-degree endpoints and average over cyclic shifts of
the colours of the second part. -/
lemma shift_peel (w : State n) :
    q * value q (whole w) ≤ q * (value q w.x + value q w.y) + survivors q w := by
  obtain ⟨x,y,z⟩ := w
  induction z using Multiset.strongInductionOn with
  | ih z ih =>
    by_cases h : ∀ e ∈ z, high q ⟨x,y,z⟩ e
    · rw [survivors_all q _ h]
      unfold value
      exact_mod_cast shift_bound q (n:=n) ⟨x,y,z⟩
    push Not at h
    obtain ⟨e,he,h⟩ := h
    obtain ⟨z',rfl⟩ := Multiset.exists_cons_of_mem he
    exact (mul_le_mul_of_nonneg_left (free_between q ⟨x,y,z'⟩ e h) (Nat.cast_nonneg q)).trans
      ((ih z' (Multiset.lt_cons_self _ _)).trans (add_le_add_right
        (survivors_grow q ⟨x,y,z'⟩ e) _))


end SparseColours.Occ.Slope
