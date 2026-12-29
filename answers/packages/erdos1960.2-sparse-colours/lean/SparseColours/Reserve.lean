module

public import SparseColours.Bipartite

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {A E : Type} [Fintype A] [Fintype E]

def ratio (A E : Type) [Fintype A] [Fintype E] :=
  (Fintype.card A:ℝ) / Fintype.card E

lemma restrict_lower [Nonempty A] [Nonempty E] (f : A → E) (hf : Function.Injective f)
    {b d : ℝ} (g : E → ℝ) (h : ∀ e ∉ Set.range f, b ≤ g e)
    (h' : d ≤ avg (fun a => g (f a))) :
    b + ratio A E*(d-b) ≤ avg g := by
  let w := fun e => if e ∈ Set.range f then g e-b else 0
  have hw : (∑ a, (g (f a) - b)) = ∑ e, w e := Fintype.sum_of_injective f hf
    (fun a => g (f a)-b) w (fun e he => by simp only [w,ite_eq_right he])
    (fun a => by simp [w])
  have hl (e : E) : b + w e ≤ g e := by
    unfold w
    split
    · linarith
    · rw [add_zero]; exact h _ (by assumption)
  refine le_trans ?_ (avg_le hl)
  rw [avg_add,avg_const]
  refine add_le_add le_rfl (le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub h' (le_refl b)) (show 0 ≤ ratio A E by unfold ratio; positivity)) ?_)
  have he : avg (fun a => g (f a)) - b = avg (fun a => g (f a)-b) := by rw [avg_sub,avg_const]
  rw [he,avg,avg,hw,ratio]
  have ha : (Fintype.card A:ℝ) ≠ 0 := by positivity
  field_simp
  exact le_rfl

/-- Expectation over a batch of additional draws from the embedded alphabet. -/
def reserve (F : Multiset E → ℝ) (f : A → E) (i : ℕ) (x : Multiset E) :=
  draws (fun y => F (y.map f + x)) i 0

omit [Fintype E] in
lemma reserve_add (F : Multiset E → ℝ) (f : A → E) (i : ℕ) (x : Multiset E) :
    avg (fun a => reserve F f i (f a ::ₘ x)) = reserve F f (i+1) x := by
  unfold reserve
  rw [draws_succ]
  simp only [Multiset.map_cons,Multiset.cons_add,Multiset.add_cons]
  rw [draws_avg]

lemma reserve_end (F : Multiset E → ℝ) (f : A → E) (i t : ℕ) (x : Multiset E) :
    avg (fun a => draws (reserve F f i) t (f a ::ₘ x)) =
      draws (reserve F f (i+1)) t x := by
  rw [← draws_end]
  simp only [reserve_add]


lemma thinning [Nonempty A] [Nonempty E] (F : Multiset E → ℝ) (f : A → E)
    (hf : Function.Injective f) (b d : ℝ) (m : ℕ)
    (h : ∀ i : ℕ, ∀ x : Multiset E, i+x.card=m → (∀ e ∈ x, e ∉ Set.range f) →
      b-d*i ≤ reserve F f i x) :
    b - d*(ratio A E*m) ≤ draws F m 0 := by
  have ht (t i : ℕ) (x : Multiset E) (hx : t+i+x.card=m)
      (he : ∀ e ∈ x, e ∉ Set.range f) :
      b - d*(i+ratio A E*t) ≤ draws (reserve F f i) t x := by
    induction t generalizing i x with
    | zero =>
      simp only [Nat.cast_zero,mul_zero,add_zero,draws]
      exact h _ _ (by omega) he
    | succ t ih =>
      rw [draws]
      have hl (e : E) (h0 : e ∉ Set.range f) :
          b - d*(i+ratio A E*t) ≤ draws (reserve F f i) t (e ::ₘ x) := by
        apply ih
        · rw [Multiset.card_cons]; omega
        intro a ha
        rcases Multiset.mem_cons.mp ha with rfl|ha
        · exact h0
        exact he _ ha
      have hr : b - d*((i+1:ℕ)+ratio A E*t) ≤
          avg (fun a => draws (reserve F f i) t (f a ::ₘ x)) := by
        rw [reserve_end]
        exact ih (i+1) x (by omega) he
      refine le_trans ?_ (restrict_lower f hf _ hl hr)
      simp only [Nat.cast_succ]
      exact le_of_eq (by ring)
  have he : reserve F f 0 = F := funext fun x => by simp [reserve,draws]
  simpa only [he,Nat.cast_zero,zero_add]
    using ht m 0 0 (by simp) (by simp)

end SparseColours.Occ
