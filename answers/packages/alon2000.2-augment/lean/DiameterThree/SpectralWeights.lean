module

public import DiameterThree.LocalTrace

@[expose] public section
open Finset Matrix
open scoped Classical
noncomputable section

namespace DiameterThree.Compress

variable {V : Type} [Fintype V]

/-- The walk matrix is diagonal in the basis U. The columns of Z have
squared lengths equal to the squared eigenvalues of the adjacency matrix. -/
structure Data (T : Finset V) (B U Z : Kernel V) (x p : V → ℝ) : Prop where
  sym : Bᵀ = B
  cover : ∀ i ∈ T, ∀ j ∈ T, 1 ≤ B i j
  diag : Uᵀ * B * U = diagonal p
  square : Zᵀ * Z = diagonal (fun i => (x i)^2)

structure Bounds (I T : Finset V) (B U Z : Kernel V) (x p w : V → ℝ) (q : ℝ) : Prop where
  range : ∀ i, 0 ≤ w i ∧ w i ≤ if i ∈ I then 1 else 0
  rank : (I.card:ℝ) ≤ (∑ i, w i) + q
  energy : (∑ i, w i * (x i)^2) ≤ ∑ j ∈ T, ∑ i ∈ I, (Z j i)^2
  defect : (∑ i, w i * |p i|) ≤ ∑ j ∈ T, surplus B j * ∑ i ∈ I, (U j i)^2

def loss (T : Finset V) : ℝ := 2 * (((Tᶜ).card:ℕ):ℝ) + 1

variable {I T : Finset V} {B U Z : Kernel V} {x p : V → ℝ}

private lemma single_sign (h : Data T B U Z x p) (I : Finset V)
    (sgn : (∀ i ∈ I, 0 ≤ p i) ∨ (∀ i ∈ I, p i ≤ 0)) :
    ∃ w, Bounds I T B U Z x p w (loss T) := by
  let Y := insert (Uᵀ *ᵥ 1) (((Tᶜ).image U) ∪ ((Tᶜ).image Z))
  obtain ⟨P,hp,hd,hz⟩ := avoid I Y
  have hu (i : V) (hi : i ∉ T) : P *ᵥ U i = 0 :=
    hz _ (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_compl.mpr hi))))
  have hv (i : V) (hi : i ∉ T) : P *ᵥ Z i = 0 :=
    hz _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_compl.mpr hi))))
  have hc : P *ᵥ (Uᵀ *ᵥ 1) = 0 := hz _ (mem_insert_self ..)
  refine ⟨fun i => P i i, hp.diag, ?_, ?_, ?_⟩
  · have a : #Y ≤ 2 * #(Tᶜ) + 1 := by
      apply (card_insert_le _ _).trans
      have b := (card_union_le ((Tᶜ).image U) ((Tᶜ).image Z)).trans
        (Nat.add_le_add card_image_le card_image_le)
      omega
    have b : (Y.card:ℝ) ≤ loss T := by unfold loss; exact_mod_cast a
    exact hd.trans (add_le_add le_rfl b)
  · rw [trace_squares Z P _ h.square,sum_with_support T _ (by
      intro v hvt; rw [hv v hvt,dotProduct_zero])]
    exact sum_le_sum fun j _ => hp.upper _
  · have a := trace_control hp h.sym h.cover hu hc
    rw [← trace_diagonal_form B U P p h.diag] at a
    apply le_trans _ a
    have nil (i : V) (hi : i ∉ I) : P i i = 0 := by
      have b := hp.diag i
      simp [hi] at b
      exact le_antisymm b.2 b.1
    rcases sgn with hs|hs
    · apply le_trans _ (le_abs_self _)
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ I
      · rw [abs_of_nonneg (hs i hi)]
      · simp [nil i hi]
    · apply le_trans _ (neg_le_abs _)
      rw [← sum_neg_distrib]
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ I
      · rw [abs_of_nonpos (hs i hi),mul_neg]
      · simp [nil i hi]

omit [Fintype V] in
lemma split_sum (I : Finset V) (r : V → Prop) [DecidablePred r] (f : V → ℝ) :
    ∑ i ∈ I, f i = (∑ i ∈ I.filter r, f i) + ∑ i ∈ I.filter (fun j => ¬ r j), f i := by
  rw [sum_filter,sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split <;> simp_all

lemma combine {w w' : V → ℝ} {q : ℝ} (r : V → Prop) [DecidablePred r]
    (h : Bounds (I.filter r) T B U Z x p w q)
    (g : Bounds (I.filter (fun j => ¬ r j)) T B U Z x p w' q) :
    Bounds I T B U Z x p (w+w') (2*q) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have a := h.range i
    have b := g.range i
    refine ⟨add_nonneg a.1 b.1, (add_le_add a.2 b.2).trans ?_⟩
    by_cases t : r i <;> simp [mem_filter,t]
  · have c := split_sum I r (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,mul_one] at c
    simp only [Pi.add_apply,sum_add_distrib]
    linarith only [h.rank,g.rank,c]
  · simp only [Pi.add_apply, add_mul,sum_add_distrib]
    apply (add_le_add h.energy g.energy).trans
    rw [← sum_add_distrib]
    exact sum_le_sum fun j _ => (split_sum I r _).symm.le
  · simp only [Pi.add_apply, add_mul,sum_add_distrib]
    apply (add_le_add h.defect g.defect).trans
    rw [← sum_add_distrib]
    exact sum_le_sum fun j _ => by rw [← mul_add,← split_sum]

lemma two_signs (h : Data T B U Z x p) (I : Finset V) :
    ∃ w, Bounds I T B U Z x p w (2*loss T) := by
  obtain ⟨w,a⟩ := single_sign h (I.filter fun i => 0 ≤ p i)
    (Or.inl fun _ hi => (mem_filter.mp hi).2)
  obtain ⟨w',b⟩ := single_sign h (I.filter fun i => ¬ 0 ≤ p i)
    (Or.inr fun _ hi => (not_le.mp (mem_filter.mp hi).2).le)
  exact ⟨_,combine (fun i => 0 ≤ p i) a b⟩

/-- Spectral weights of the compressed inner and outer sign spaces. -/
lemma weight_certificate (h : Data T B U Z x p) :
    ∃ w : V → ℝ, Bounds univ T B U Z x p w (2*(2*loss T)) ∧
      (∑ i, if |x i| ≤ 1 then w i * |p i| else 0) ≤
        ∑ j ∈ T, surplus B j * ∑ i ∈ univ.filter (fun i => |x i| ≤ 1), (U j i)^2 := by
  obtain ⟨w,a⟩ := two_signs h (univ.filter fun i => |x i| ≤ 1)
  obtain ⟨w',b⟩ := two_signs h (univ.filter fun i => ¬ |x i| ≤ 1)
  refine ⟨_,combine (fun i => |x i| ≤ 1) a b, le_trans ?_ a.defect⟩
  apply sum_le_sum
  intro i _
  split
  next hi =>
    have v := b.range i
    simp [not_lt.mpr hi] at v
    simp [le_antisymm v.2 v.1]
  next => exact mul_nonneg (a.range i).1 (abs_nonneg _)

end DiameterThree.Compress
