module

public import FactorObstructions.Gadget

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

omit [Fintype E] [Fintype V] in
lemma double (hg : G.Loopless) (S : Finset V) (e : E) :
    (∑ v ∈ S, if G.hits v e then 1 else 0 : ℕ) =
      (if G.crosses S e then 1 else 0) +
        2 * (if G.left e ∈ S ∧ G.right e ∈ S then 1 else 0) := by
  have hh (v : V) : (if G.hits v e then 1 else 0 : ℕ) =
      (if G.left e = v then 1 else 0) + (if G.right e = v then 1 else 0) := by
    by_cases hl : G.left e = v
    · have hr : G.right e ≠ v := fun h => hg e (hl.trans h.symm)
      simp [hl,hr,hits]
    simp [hl,hits]
  simp only [hh,sum_add_distrib,sum_ite_eq]
  unfold crosses
  by_cases hl : G.left e ∈ S <;> by_cases hr : G.right e ∈ S <;> simp [hl,hr]

omit [Fintype V] in
lemma degree_sum (hg : G.Loopless) (M : Finset E) (S : Finset V) :
    (∑ v ∈ S, (M ∩ G.star v).card) =
      (M ∩ G.cut S).card + 2 * (M.filter fun e => G.left e ∈ S ∧ G.right e ∈ S).card := by
  have hs (v : V) : (M ∩ G.star v).card =
      ∑ e ∈ M, if G.hits v e then 1 else 0 := by
    have he : M ∩ G.star v = M.filter (G.hits v) := by ext; simp [mem_star]
    simp [he,sum_boole]
  have hc : M ∩ G.cut S = M.filter (G.crosses S) := by ext; simp [mem_cut]
  simp only [hs]
  rw [sum_comm]
  simp only [double hg,sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id,hc]

omit [Fintype V] in
lemma Packing.even_cut (p : G.Packing M) (hg : G.Loopless) (S : Finset V) :
    Even (M ∩ G.cut S).card := by
  have hd (v : V) : (M ∩ G.star v).card = 2 * ((M ∩ G.star v).card / 2) := by
    rcases p v with h|h <;> omega
  have hs : (∑ v ∈ S, (M ∩ G.star v).card) =
      2 * ∑ v ∈ S, ((M ∩ G.star v).card / 2) := by
    rw [mul_sum]
    exact sum_congr rfl fun v _ => hd v
  rw [degree_sum hg] at hs
  rw [Nat.even_iff]
  omega

omit [Fintype V] in
lemma Packing.degree (p : G.Packing M) (v : V) : ∑ e ∈ G.star v, mark M e ≤ 2 := by
  simp only [mark,sum_ite_mem,inter_comm (G.star v),sum_const,nsmul_eq_mul,mul_one]
  rcases p v with h|h <;> rw [h] <;> norm_num

omit [Fintype V] in
lemma Packing.feasible (p : G.Packing M) (hg : G.Loopless) : G.Feasible (mark M) := by
  refine ⟨fun _ => by unfold mark; split <;> simp,fun _ => by unfold mark; split <;> simp,
    p.degree, ?_⟩
  intro S A ha ho
  have hd : ∃ e ∈ G.cut S, ¬(e ∈ M ↔ e ∈ A) := by
    by_contra! hn
    have he : M ∩ G.cut S = A := by
      ext e
      exact ⟨fun h => (hn e (mem_inter.mp h).2).mp (mem_inter.mp h).1,
        fun h => mem_inter.mpr ⟨(hn e (ha h)).mpr h,ha h⟩⟩
    have := p.even_cut hg S
    rw [he] at this
    exact Nat.not_even_iff_odd.mpr ho this
  obtain ⟨e,he,hd⟩ := hd
  unfold blossom
  have hz (a : E) : 0 ≤ if a ∈ A then 1 - mark M a else mark M a := by
    by_cases hm : a ∈ M <;> by_cases hh : a ∈ A <;> simp [hm,hh,mark]
  apply le_trans _ (single_le_sum (fun a _ => hz a) he)
  by_cases hh : e ∈ M <;> simp [hh] at hd <;> simp [hh,hd,mark]

end FactorObstructions.Graph
