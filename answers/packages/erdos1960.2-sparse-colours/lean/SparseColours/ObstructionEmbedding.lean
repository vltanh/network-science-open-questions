module

public import SparseColours.BlockDraws
public import SparseColours.NoRepeatTail

/-! Counting failed prefixes under an injection of the vertex set. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Obstruction

open Occ

variable {A V : Type} [Fintype A] [Fintype V] {L : ℕ}

private lemma edge_inj (f : A ↪ V) : Function.Injective (edgeMap f) := by
  intro x y h
  exact Subtype.ext (Prod.ext
    (f.injective (congrArg (fun e : Pair V => e.val.1) h))
    (f.injective (congrArg (fun e : Pair V => e.val.2) h)))

private lemma key_edge (f : A ↪ V) (x : Pair A) :
    key (edgeMap f x) = (key x).map f := by
  simp [key,edgeMap]

private def liftPrefix (f : A ↪ V) (L : ℕ) : Fresh A L ↪ Fresh V L where
  toFun ω := ⟨fun i => edgeMap f (ω.val i),by
    intro i j h
    apply ω.property
    change key (ω.val i) = key (ω.val j)
    apply Finset.map_injective f
    rw [← key_edge,← key_edge]
    exact h⟩
  inj' := by
    intro ω τ h
    apply Subtype.ext
    funext i
    exact edge_inj f (congrArg (fun v : Fresh V L => v.val i) h)

private lemma last_lift (f : A ↪ V) (ω : Fresh A L) :
    lastGraph 0 ((liftPrefix f L) ω).val = (lastGraph 0 ω.val).map (edgeMap f) := by
  rw [last_list,last_list,add_zero,add_zero]
  change _ = (↑((List.ofFn ω.val).map (edgeMap f)) : Multiset (Pair V))
  rw [List.map_ofFn]
  rfl

variable (q : ℕ) [NeZero q] (r : ℕ)

private lemma no_repair (f : A ↪ V) (ω : Fresh A L) :
    feasible q r (lastGraph 0 ((liftPrefix f L) ω).val) ≤
      feasible q r (lastGraph 0 ω.val) := by
  rw [last_lift]
  let x := lastGraph 0 ω.val
  obtain ⟨c,hc⟩ := exists_opt q (x.map (edgeMap f))
  have h : opt q x ≤ opt q (x.map (edgeMap f)) := by
    rw [← hc,cost_lift]
    exact opt_le q _ _
  change feasible q r (x.map (edgeMap f)) ≤ feasible q r x
  unfold feasible
  split
  · rename_i he
    rw [ite_eq_left (h.trans he)]
  split <;> norm_num

private lemma failure_count (hL : L ≤ lengthAll V) :
    allowed V L * failureProb V q r L =
      ∑ ω : Fresh V L, (1 - feasible q r (lastGraph 0 ω.val)) := by
  have := Fintype.card_pos_iff.mp (fresh_pos hL)
  rw [failure_formula q r hL,survivesAt,← avg_const (A:=Fresh V L) 1,← avg_sub,
    avg,← mul_assoc]
  change allowed V L * (allowed V L)⁻¹ * _ = _
  rw [mul_inv_cancel₀ (allowed_pos hL).ne',one_mul,avg_const]

/-- Each failed prefix on the smaller vertex set gives a distinct failed
prefix on the larger one. -/
lemma failure_embed (f : A ↪ V) (ha : L ≤ lengthAll A) (hv : L ≤ lengthAll V) :
    allowed A L * failureProb A q r L ≤ allowed V L * failureProb V q r L := by
  rw [failure_count q r ha,failure_count q r hv]
  let T (ω : Fresh V L) := 1 - feasible q r (lastGraph 0 ω.val)
  have ht (ω : Fresh V L) : 0 ≤ T ω := by
    unfold T feasible
    split <;> norm_num
  calc
    _ ≤ ∑ ω : Fresh A L, T (liftPrefix f L ω) := sum_le_sum fun ω _ =>
      sub_le_sub_left (no_repair q r f ω) 1
    _ = ∑ τ ∈ univ.map (liftPrefix f L), T τ := (sum_map _ _ _).symm
    _ ≤ ∑ τ, T τ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun τ _ _ => ht τ)

end SparseColours.Obstruction
