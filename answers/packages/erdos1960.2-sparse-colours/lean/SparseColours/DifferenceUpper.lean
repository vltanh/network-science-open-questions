module

public import SparseColours.DifferenceError
public import SparseColours.RelativeMass

/-! Unit differences of observables that ignore leaves and of the failure probability. -/

@[expose] public section
open Filter
open scoped Classical
noncomputable section

namespace SparseColours.Differences

open Occ
open Real (sqrt exp)

variable {n t L b : ℕ} {ε : ℝ}

private lemma prefix_eq {i N : ℕ} (h : i ≤ N) (ω : Fresh (Fin n) N) :
    prefixBag ω i = edgeBag (initial h ω) := by
  unfold prefixBag edgeBag
  have he : (List.ofFn ω.val).take i = List.ofFn (initial h ω).val := by
    apply List.ext_getElem
    · simp [min_eq_left h]
    intro j hj hj'
    rw [List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
    rfl
  rw [he]

private lemma fresh_nonempty {V : Type} [Fintype V] {i : ℕ} (h : i ≤ lengthAll V) :
    Nonempty (Fresh V i) := Fintype.card_pos_iff.mp (fresh_pos h)

private lemma bounded_avg {A : Type} [Fintype A] [Nonempty A] {F : A → ℝ}
    (h : ∀ a, |F a| ≤ 1) : |avg F| ≤ 1 := by
  rw [abs_le]
  exact ⟨(avg_const (A:=A) (-1)).symm.le.trans (avg_le fun a => (abs_le.mp (h a)).1),
    (avg_le fun a => (abs_le.mp (h a)).2).trans_eq (avg_const _)⟩

private lemma avg_fair {A : Type} [Fintype A] (F : A → ℕ → ℝ) :
    avg (fun a => fairMean b (F a)) = fairMean b (fun i => avg fun a => F a i) :=
  avg_comm (fun a σ => F a (heads σ))

/-- A single-coordinate test of a path gives a common binomial convolution for
the expectations at every count in the interval. -/
lemma coordinate (hshift : PathShift n t L b ε) (hsize : L+t ≤ n.choose 2)
    {U : Multiset (Pair (Fin n)) → ℝ} (hl : ignoresLeaves U) (hu : ∀ x, |U x| ≤ 1)
    {f : ℕ → ℝ} (hf : ∀ i, t ≤ i → i ≤ L →
      f i = avg fun ω : Fresh (Fin n) i => U (edgeBag ω)) :
    BinApprox t L b ε f := by
  have hL : L+t ≤ lengthAll (Fin n) := by simpa [lengthAll]
  have := fresh_nonempty hL
  obtain ⟨Y,_,hY⟩ := hshift
  let V : Multiset (Pair (Fin n)) → Set.Icc (-1:ℝ) 1 := fun x => ⟨U x,abs_le.mp (hu x)⟩
  have hv : ignoresLeaves V := fun x e he => Subtype.ext (hl x e he)
  refine ⟨fun i => avg fun ω => avg fun σ => U (Y ω σ i),
    fun _ => bounded_avg fun _ => bounded_avg fun _ => hu _,?_⟩
  intro i ht hi
  have his : i ≤ L+t := by omega
  have he := hY V hv (fun p => (p i).val) (fun p => abs_le.mpr (p i).property)
  simp only [onBand,ht,hi,and_self,ite_true,V,prefix_eq his,avg_fair] at he
  have h₁ : (avg fun ω : Fresh (Fin n) (L+t) => U (edgeBag (initial his ω))) =
      (avg fun ω : Fresh (Fin n) i => U (edgeBag ω)) := by
    convert! avg_initial his hL (fun ω => U (edgeBag ω)) using 2
  rw [hf i ht hi,← h₁]
  exact he

private lemma long_enough (Γ : ℕ) (hn : 2*(2*Γ)+2 ≤ n) (ht : t ≤ Γ*n) :
    Γ*n + t ≤ n.choose 2 := by
  have hs := many_edges hn
  rw [mul_assoc] at hs
  omega

/-- A single constant works for all statistics and all orders. -/
lemma statistic_bound (H : BinomialShift) (D Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ U : Multiset (Pair (Fin n)) → ℝ, ignoresLeaves U → (∀ x, |U x| ≤ 1) →
      ∀ m k : ℕ, 1 ≤ m → 1 ≤ k → n ≤ D*m → m+k ≤ Γ*n →
        |(fwdDiff 1)^[k] (fun i => avg fun ω : Fresh (Fin n) i => U (edgeBag ω)) m| ≤
          (C * Real.sqrt ((k:ℝ)/n))^k := by
  obtain ⟨c,hc,ha⟩ := H D Γ
  refine ⟨4 / sqrt c,by positivity,?_⟩
  filter_upwards [ha,eventually_ge_atTop (2*(2*Γ)+2)] with n hs hn
  intro U hl hu m k _ hk hd hm
  obtain ⟨b,hb,_,h⟩ := hs m hd (by omega)
  exact approx_bound hc (by omega) hk hb hm
    (coordinate h (long_enough Γ hn (by omega)) hl hu (fun _ _ _ => rfl))

/-- The failure distribution is the expectation of a statistic ignoring leaves. -/
lemma failure_bound (H : BinomialShift) (D Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r m k : ℕ,
      1 ≤ m → 1 ≤ k → n ≤ D*m → m+k ≤ Γ*n →
        |(fwdDiff 1)^[k] (failureProb (Fin n) q r) m| ≤
          (C * Real.sqrt ((k:ℝ)/n))^k := by
  obtain ⟨c,hc,ha⟩ := H D Γ
  refine ⟨4 / sqrt c,by positivity,?_⟩
  filter_upwards [ha,eventually_ge_atTop (2*(2*Γ)+2)] with n hs hn
  intro q _ hq r m k _ hk hd hm
  obtain ⟨b,hb,_,h⟩ := hs m hd (by omega)
  have hsize := long_enough Γ hn (show m ≤ Γ*n by omega)
  let U : Multiset (Pair (Fin n)) → ℝ := fun x => 1 - feasible q r x
  have hl : ignoresLeaves U := fun x e he => congrArg (fun a : ℝ => 1-a)
    (leaf_invariant hq r x e he)
  have hu (x) : |U x| ≤ 1 := by unfold U feasible; split <;> norm_num
  refine approx_bound hc (by omega) hk hb hm (coordinate h hsize hl hu ?_)
  intro i _ hi
  have his : i ≤ n.choose 2 := by omega
  have := fresh_nonempty (V:=Fin n) (i:=i) (by simpa [lengthAll])
  have hh := (success_moments q r his).1
  simp only [U,avg_sub,avg_const,hh,sub_sub_cancel]

end SparseColours.Differences
