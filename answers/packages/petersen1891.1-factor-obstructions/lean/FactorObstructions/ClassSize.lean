module

public import FactorObstructions.SlotColors
public import FactorObstructions.Partition

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

namespace Frame

open Gadget Barrier

variable {I : Type*} [Fintype I] {f : Nodes V E → Option I} {i j : I} {b k : Bool}

noncomputable def tally (f : Nodes V E → Option I) (e : E) (a : Option I) : ℕ :=
  (if f (port e true) = a then 1 else 0) + (if f (port e false) = a then 1 else 0)

noncomputable def matched (f : Nodes V E → Option I) (e : E) (i : I) : ℕ :=
  if f (port e false) = some i ∧ f (port e true) = some i then 1 else 0

omit [Fintype I] in
lemma split_count (f : Nodes V E → Option I) (a : Option I) :
    Barrier.count f a =
      (∑ v : V, ((if f (slot v true) = a then (1 : ℕ) else 0) +
        (if f (slot v false) = a then 1 else 0))) + ∑ e, tally f e a := by
  simp only [Barrier.count,card_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_bool]
  rfl

lemma deleted_count (hf : Normal (frame G) f) :
    Barrier.count f none = 2 * (both f).card + ∑ e, tally f e none := by
  rw [split_count]
  congr 1
  unfold both
  rw [card_filter,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have he : f (slot v true) = none ↔ f (slot v false) = none :=
    ⟨twins hf _ _ _,twins hf _ _ _⟩
  simp only [he]
  split <;> decide

lemma retained_ports (hf : Normal (frame G) f) (e : E) (i : I) :
    2 * matched f e i +
      (if e ∈ G.boundary (diff f) (zone f i) then 1 else 0) ≤ tally f e (some i) := by
  by_cases he : e ∈ G.boundary (diff f) (zone f i)
  · rcases mem_boundary.mp he with ⟨hl,hr⟩|⟨hr,hl⟩
    · simp [he,tally,matched,(port_iff hf e false).mp hl,zone_port hf e true hr]
    simp [he,tally,matched,(port_iff hf e true).mp hr,zone_port hf e false hl]
  simp only [he, ↓reduceIte, add_zero,matched]
  split
  · rename_i ha
    simp [ha.1,ha.2,tally]
  simp

lemma retained_count (hf : Normal (frame G) f) (i : I) :
    (zone f i).card + (∑ e, matched f e i) +
      (G.boundary (diff f) (zone f i)).card / 2 ≤ Barrier.count f (some i) / 2 := by
  have hv : 2 * (zone f i).card ≤
      ∑ v : V, ((if f (slot v true) = some i then (1 : ℕ) else 0) +
        (if f (slot v false) = some i then 1 else 0)) := by
    unfold zone
    rw [card_filter,mul_sum]
    refine sum_le_sum fun v _ => ?_
    split
    · rename_i hh
      simp [hh.1,hh.2]
    simp
  have he := sum_le_sum (s := univ) fun e _ => retained_ports hf e i
  rw [sum_add_distrib,← mul_sum,sum_ite_mem,univ_inter,sum_const,smul_eq_mul,mul_one] at he
  rw [split_count]
  omega

lemma port_budget (hf : Normal (frame G) f) :
    Fintype.card E ≤ (∑ e, tally f e none) + ∑ i, ∑ e, matched f e i := by
  rw [sum_comm,← sum_add_distrib]
  have ht (e : E) : 1 ≤ tally f e none + ∑ i, matched f e i := by
    rcases hf.agrees _ _ (pair_adj G e) with h|h|h
    · unfold tally; simp [h]; omega
    · unfold tally; simp [h]; omega
    cases h₀ : f (port e true) with
    | none => unfold tally; simp [h,h₀]; omega
    | some i =>
      have he : matched f e i = 1 := by simp [matched,h,h₀]
      have := single_le_sum (s := univ) (f := matched f e) (fun _ _ => Nat.zero_le _)
        (mem_univ i)
      omega
  simpa using sum_le_sum (s := univ) fun e _ => ht e

lemma obstruction (hf : Normal (frame G) f) :
    G.Obstruction (diff f) (both f) (zone f) := by
  refine ⟨regions hf,?_⟩
  have hs := (regions hf).size
  have hd := hf.short
  unfold Barrier.cost at hd
  rw [deleted_count hf] at hd
  simp only [Nodes,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool] at hd
  have hi := sum_le_sum (s := univ) fun i _ => retained_count hf i
  rw [sum_add_distrib,sum_add_distrib] at hi
  have he := port_budget hf
  omega

end Frame

end FactorObstructions.Graph
