module

public import FactorObstructions.Gadget

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

namespace Gadget

variable {X : Labels V E → ℝ} {N : Finset (Labels V E)}

noncomputable def project (N : Finset (Labels V E)) : Finset E :=
  univ.filter fun e => pair e ∉ N

omit [Fintype V] in
lemma mark_project (N : Finset (Labels V E)) (e : E) :
    mark (project N) e = 1 - mark N (pair e) := by
  by_cases h : pair e ∈ N <;> simp [mark,project,h]

lemma link_total (m : (lift G).Matching X N) (e : E) (b : Bool) :
    mark N (link e b true) + mark N (link e b false) = mark (project N) e := by
  have h := m.mark_degree (port e b)
  rw [port_row] at h
  rw [mark_project]
  linarith

noncomputable def load (G : Graph V E) (N : Finset (Labels V E)) (v : V) (e : E)
    (j : Bool) : ℝ :=
  (if G.right e = v then mark N (link e true j) else 0) +
  (if G.left e = v then mark N (link e false j) else 0)

lemma load_total (hg : G.Loopless) (m : (lift G).Matching X N) (v : V) (e : E) :
    load G N v e true + load G N v e false =
      if G.hits v e then mark (project N) e else 0 := by
  unfold load
  rw [add_add_add_comm]
  by_cases hl : G.left e = v <;> by_cases hr : G.right e = v
  · exact (hg e (hl.trans hr.symm)).elim
  all_goals simp [hl,hr,hits,link_total m]

lemma project_row (hg : G.Loopless) (m : (lift G).Matching X N) (v : V) :
    (((project N ∩ G.star v).card : ℝ)) = 2 - 2 * mark N (loop v) := by
  have hs (j : Bool) : (∑ e, load G N v e j) = 1 - mark N (loop v) := by
    have h := m.mark_degree (slot v j)
    rw [slot_row] at h
    exact eq_sub_of_add_eq' h
  have ht := congrArg₂ (· + ·) (hs true) (hs false)
  rw [← sum_add_distrib] at ht
  simp only [load_total hg m,← sum_filter] at ht
  simp only [mark,sum_ite_mem,sum_const,nsmul_eq_mul,
    mul_one] at ht
  rw [inter_comm,star]
  unfold mark
  linarith

lemma packing (hg : G.Loopless) (m : (lift G).Matching X N) : G.Packing (project N) := by
  intro v
  have ht := project_row hg m v
  by_cases h : loop v ∈ N
  · left
    simp [mark,h] at ht
    exact card_eq_zero.mpr ht
  right
  simp [mark,h] at ht
  exact_mod_cast ht

def cost (w : E → ℝ) : Labels V E → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun e => - w e) fun _ => 0)

lemma score (X : Labels V E → ℝ) (w : E → ℝ) :
    weight (cost w) X = ∑ e, - w e * X (pair e) := by
  simp [weight,cost,Fintype.sum_sum_type,pair]

lemma gain (G : Graph V E) (x w : E → ℝ) (N : Finset (Labels V E))
    (h : weight (cost w) (mass G x) ≤ ∑ a ∈ N, cost w a) :
    weight w x ≤ ∑ e ∈ project N, w e := by
  rw [← mark_weight,score,score] at h
  simp only [pair, mass, Sum.elim_inl, Sum.elim_inr, neg_mul,mul_sub,mul_one,
    sum_neg_distrib,sum_sub_distrib] at h
  rw [← mark_weight]
  simp only [weight,mark_project,pair,mul_sub,mul_one,sum_sub_distrib]
  linarith

end Gadget

end FactorObstructions.Graph
