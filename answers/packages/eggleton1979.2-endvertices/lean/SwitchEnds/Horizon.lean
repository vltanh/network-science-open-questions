module

public import SwitchEnds.Effects

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SwitchEnds

variable {D V : Type} {I A : Type}

/-- Transfer every feasible word and preserve a prescribed count threshold at its end. See `thm:trace`. -/
theorem transport {R : A → Rule I} (h : Bounded R) (w : List A)
    {n n' m : I → ℕ} {t k : ℕ} (len : w.length ≤ k)
    (eq : clip (t + 2*k) n = clip (t + 2*k) n') (r : Run R w n m) :
    ∃ m', Run R w n' m' ∧ clip t m = clip t m' := by
  induction w generalizing n n' k with
  | nil =>
    change n = m at r
    subst m
    refine ⟨n', rfl, ?_⟩
    funext i
    have hi := congrFun eq i
    unfold clip at hi ⊢
    omega
  | cons a w ih =>
    cases k with
    | zero => simp at len
    | succ k =>
      change Fits (R a) n ∧ Run R w (target (R a) n) m at r
      have ok : Fits (R a) n' := by
        intro i
        have := h a i
        have := r.1 i
        have hi := congrFun eq i
        unfold clip at hi
        omega
      have red : clip (t + 2*k) (target (R a) n) = clip (t + 2*k) (target (R a) n') := by
        funext i
        have := h a i
        have hi := congrFun eq i
        unfold clip at hi ⊢
        unfold target
        omega
      obtain ⟨u, w', e⟩ := ih (Nat.le_of_succ_le_succ len) red r.2
      exact ⟨u, ⟨ok, w'⟩, e⟩

theorem effect_sum {R : A → Rule I} {w : List A} {n m : I → ℕ} (r : Run R w n m) :
    net R w = diff n m := by
  induction w generalizing n with
  | nil =>
    change n = m at r
    exact (diff_zero.mpr r).symm
  | cons a w ih =>
    change Fits (R a) n ∧ Run R w (target (R a) n) m at r
    rw [net, ih r.2, change_eq r.1]
    funext i
    rw [Pi.add_apply]
    unfold diff
    omega

/-- Words from the same stock agree in output precisely when their total changes agree. See `lem:outputs`. -/
theorem outputs {R : A → Rule I} {w v : List A} {n m p : I → ℕ}
    (r : Run R w n m) (s : Run R v n p) : m = p ↔ net R w = net R v := by
  rw [effect_sum r, effect_sum s, diff_eq]

theorem forward_radius {R : A → Rule I} (h : Bounded R) {n n' : I → ℕ} (k : ℕ)
    (eq : clip (2 + 2*k) n = clip (2 + 2*k) n') :
    (∃ w m, w.length ≤ k ∧ Run R w n m ∧ ∃! p, Neighbor R m p) →
    (∃ w m, w.length ≤ k ∧ Run R w n' m ∧ ∃! p, Neighbor R m p) := by
  rintro ⟨w, m, len, path, unique⟩
  obtain ⟨z, p, e⟩ := transport h w len eq path
  refine ⟨w, z, len, p, (signature R z).mpr ?_⟩
  rw [← threshold h z, ← e, threshold h m]
  exact (signature _ _).mp unique

/-- Detect the presence of an endvertex within a bounded number of steps. See `cor:radius`. -/
theorem radius {R : A → Rule I} (h : Bounded R) {n n' : I → ℕ} (k : ℕ)
    (eq : clip (2 + 2*k) n = clip (2 + 2*k) n') :
    (∃ w m, w.length ≤ k ∧ Run R w n m ∧ ∃! p, Neighbor R m p) ↔
    (∃ w m, w.length ≤ k ∧ Run R w n' m ∧ ∃! p, Neighbor R m p) := by
  exact ⟨forward_radius h k eq, forward_radius h k eq.symm⟩

end SwitchEnds
