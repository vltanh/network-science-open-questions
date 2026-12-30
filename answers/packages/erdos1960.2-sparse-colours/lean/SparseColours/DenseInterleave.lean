module

public import SparseColours.DeviationDefs
public import SparseColours.BlockDraws
public import SparseColours.Crossing

/-! Interleaving simple edge sequences on disjoint vertex sets. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Dense

open Occ

variable {A B V : Type} [Fintype A] [Fintype B] [Fintype V] {m L : ℕ}

/-- The slots occupied by edges of the first block of vertices. -/
private abbrev Slots (m L : ℕ) := {s : Finset (Fin m) // s.card = L}

private def places (s : Slots m L) : Fin L ⊕ Fin (m-L) ≃ Fin m :=
  let a : Fin L ≃ {i : Fin m // i ∈ s.val} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, s.property])
  let b : Fin (m-L) ≃ {i : Fin m // i ∉ s.val} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, s.property, Fintype.card_fin,
      Fintype.card_fin])
  (a.sumCongr b).trans (Equiv.sumCompl (fun i => i ∈ s.val))

private lemma place_left (s : Slots m L) (i : Fin L) :
    places s (.inl i) ∈ s.val := by
  simp only [places, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.sumCompl_apply_inl]
  exact Subtype.property _

private lemma place_right (s : Slots m L) (i : Fin (m-L)) :
    places s (.inr i) ∉ s.val := by
  simp only [places, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.sumCompl_apply_inr]
  exact @Subtype.property (Fin m) (fun j => j ∉ s.val) _

private lemma key_injective (f : A ↪ V) (ω : Fresh A L) :
    Function.Injective (fun i => key (edgeMap f (ω.val i))) := by
  have he (i : Fin L) : key (edgeMap f (ω.val i)) = (key (ω.val i)).map f := by
    simp [key,edgeMap]
  simp only [he]
  exact (Finset.map_injective f).comp ω.property

variable (e : A ⊕ B ≃ V)

private lemma mixed_keys (a : Pair A) (b : Pair B) :
    key (edgeMap (left e) a) ≠ key (edgeMap (right e) b) := by
  intro h
  rcases same_key.mp h with h|h
  · exact Sum.inl_ne_inr (e.injective (show e (.inl a.val.1) = e (.inr b.val.1) from
      congrArg (fun z : Pair V => z.val.1) h))
  · exact Sum.inl_ne_inr (e.injective (show e (.inl a.val.1) = e (.inr b.val.2) from
      congrArg (fun z : Pair V => z.val.1) h))

private def weave (s : Slots m L) (ω : Fresh A L) (τ : Fresh B (m-L)) : Fresh V m :=
  let f := fun i => edgeMap (left e) (ω.val i)
  let g := fun i => edgeMap (right e) (τ.val i)
  ⟨Sum.elim f g ∘ (places s).symm, by
    have he : key ∘ Sum.elim f g = Sum.elim (key ∘ f) (key ∘ g) := by
      funext i
      cases i <;> rfl
    change Function.Injective ((key ∘ Sum.elim f g) ∘ (places s).symm)
    rw [he]
    exact ((key_injective (left e) ω).sumElim (key_injective (right e) τ)
      fun i j => mixed_keys e _ _).comp (places s).symm.injective⟩

private lemma weave_left (s : Slots m L) (ω : Fresh A L) (τ : Fresh B (m-L)) (i : Fin L) :
    (weave e s ω τ).val (places s (.inl i)) = edgeMap (left e) (ω.val i) := by
  simp [weave]

private lemma weave_right (s : Slots m L) (ω : Fresh A L) (τ : Fresh B (m-L)) (i : Fin (m-L)) :
    (weave e s ω τ).val (places s (.inr i)) = edgeMap (right e) (τ.val i) := by
  simp [weave]

private lemma recover (s : Slots m L) (ω : Fresh A L) (τ : Fresh B (m-L)) (i : Fin m) :
    i ∈ s.val ↔ ∃ a : A, ((weave e s ω τ).val i).val.1 = left e a := by
  obtain ⟨i,rfl⟩ := (places s).surjective i
  cases i with
  | inl j =>
    rw [weave_left]
    exact ⟨fun _ => ⟨(ω.val j).val.1,rfl⟩, fun _ => place_left s j⟩
  | inr j =>
    rw [weave_right]
    refine ⟨fun h => (place_right s j h).elim, ?_⟩
    rintro ⟨a,ha⟩
    have he : e (.inr (τ.val j).val.1) = e (.inl a) := ha
    exact (Sum.inr_ne_inl (e.injective he)).elim

private lemma edge_injective (f : A ↪ V) : Function.Injective (edgeMap f) := by
  intro x y h
  exact Subtype.ext (Prod.ext
    (f.injective (congrArg (fun v : Pair V => v.val.1) h))
    (f.injective (congrArg (fun v : Pair V => v.val.2) h)))

private def interleave (m L : ℕ) :
    (Slots m L × Fresh B (m-L)) × Fresh A L ↪ Fresh V m where
  toFun t := weave e t.1.1 t.2 t.1.2
  inj' := by
    rintro ⟨⟨s,τ⟩,ω⟩ ⟨⟨s',τ'⟩,ω'⟩ (h : weave e s ω τ = weave e s' ω' τ')
    have hs : s = s' := by
      refine Subtype.ext (Finset.ext fun i => ?_)
      rw [recover e s ω τ, recover e s' ω' τ', h]
    subst s'
    have hw : ω = ω' := by
      refine Subtype.ext (funext fun i => edge_injective (left e) ?_)
      rw [← weave_left e s ω τ, ← weave_left e s ω' τ', h]
    have ht : τ = τ' := by
      refine Subtype.ext (funext fun i => edge_injective (right e) ?_)
      rw [← weave_right e s ω τ, ← weave_right e s ω' τ', h]
    rw [hw,ht]

variable (q : ℕ) [NeZero q] {r R : ℕ}

omit [NeZero q] in
private lemma cost_positions (ω : Fresh V m) (c : V → Fin q) :
    cost q (lastGraph 0 ω.val) c =
      ∑ i, if c (ω.val i).val.1 = c (ω.val i).val.2 then 1 else 0 := by
  rw [last_list, add_zero, cost, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn,
    List.sum_ofFn]
  rfl

private lemma no_repair (hr : r ≤ R) (s : Slots m L) (ω : Fresh A L) (τ : Fresh B (m-L)) :
    feasible q r (lastGraph 0 (weave e s ω τ).val) ≤ feasible q R (lastGraph 0 ω.val) := by
  have h : opt q (lastGraph 0 ω.val) ≤ opt q (lastGraph 0 (weave e s ω τ).val) := by
    obtain ⟨c,hc⟩ := exists_opt q (lastGraph 0 (weave e s ω τ).val)
    refine (opt_le q _ (c ∘ left e)).trans ?_
    rw [← hc, cost_positions, cost_positions, ← (places s).sum_comp _, Fintype.sum_sum_type]
    simp only [weave_left]
    exact Nat.le_add_right _ _
  unfold feasible
  split
  · rename_i he
    rw [ite_eq_left (h.trans (he.trans hr))]
  split <;> norm_num

private lemma failure_count (r : ℕ) (hL : L ≤ lengthAll V) :
    allowed V L * failureProb V q r L =
      ∑ ω : Fresh V L, (1 - feasible q r (lastGraph 0 ω.val)) := by
  have := Fintype.card_pos_iff.mp (fresh_pos hL)
  rw [failure_formula q r hL, survivesAt, ← avg_const (A:=Fresh V L) 1, ← avg_sub,
    avg, ← mul_assoc]
  change allowed V L * (allowed V L)⁻¹ * _ = _
  rw [mul_inv_cancel₀ (allowed_pos hL).ne', one_mul, avg_const]

include e in
/-- Every choice of internal slots, failed internal word and external word
gives a distinct failure on the full vertex set. -/
lemma interleave_count (hr : r ≤ R) (ha : L ≤ lengthAll A) (hv : m ≤ lengthAll V) :
    (m.choose L:ℝ) * allowed B (m-L) * (allowed A L * failureProb A q R L) ≤
      allowed V m * failureProb V q r m := by
  rw [failure_count q R ha, failure_count q r hv]
  let T (ω : Fresh V m) := 1 - feasible q r (lastGraph 0 ω.val)
  have ht (ω : Fresh V m) : 0 ≤ T ω := by
    unfold T feasible
    split <;> norm_num
  calc
    _ = ∑ p : (Slots m L × Fresh B (m-L)) × Fresh A L,
        (1 - feasible q R (lastGraph 0 p.2.val)) := by
      simp only [Fintype.sum_prod_type, sum_const, nsmul_eq_mul, card_univ,
        Fintype.card_prod, Nat.cast_mul, Slots, Fintype.card_finset_len, Fintype.card_fin,
        allowed]
    _ ≤ ∑ p, T (interleave e m L p) := sum_le_sum fun p _ =>
      sub_le_sub_left (no_repair e q hr p.1.1 p.2 p.1.2) 1
    _ = ∑ τ ∈ univ.map (interleave e m L), T τ := (sum_map _ _ _).symm
    _ ≤ ∑ τ, T τ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun τ _ _ => ht τ)

end SparseColours.Dense
