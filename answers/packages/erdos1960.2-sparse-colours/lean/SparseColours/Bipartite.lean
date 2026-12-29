module

public import SparseColours.Reach

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V] {m q : ℕ}

lemma sparse_reach (hn : 2 ≤ Fintype.card V) (hm : 4*m ≤ Fintype.card V) (u : V) :
    draws (cluster u) m 0 ≤ 2 := by
  let _ := pair_nonempty hn
  have hp : 0 < (Fintype.card V:ℝ) :=
    Nat.cast_pos.mpr (show 0 < Fintype.card V by omega)
  induction m generalizing u with
  | zero =>
    refine (reach_size u 0).trans ?_
    simp
  | succ m ih =>
    refine (draws_le (reach_size u) _ 0).trans ?_
    rw [draws_add,draws_const,draws_mark,draws_avg]
    have he (e : Pair V) :
        draws (fun y => flag (incident u) e * cluster (other u e) y) m 0 ≤
          flag (incident u) e * 2 := by
      rw [draws_mul]
      exact mul_le_mul_of_nonneg_left (ih (by omega) _) (by unfold flag; split <;> simp)
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (avg_le he) (by positivity))) ?_
    have hr : avg (flag (incident u)) = 2 / Fintype.card V := incident_rate hn u
    rw [avg_mul,hr]
    have h : 4*((m:ℝ)+1) ≤ Fintype.card V := by exact_mod_cast hm
    field_simp
    linarith only [h]

def linkedEdge (x : Graph V) (e : Pair V) := connectedAt e.val.1 e.val.2 x

lemma cluster_total (x : Graph V) :
    ∑ u, cluster u x = (Fintype.card V:ℝ)*(Fintype.card V-1:ℝ)*avg (linkedEdge x) +
      Fintype.card V := by
  rw [← pair_normalise,avg]
  have hh := pair_total_diag (fun u v => connectedAt u v x)
  have hd (u : V) : connectedAt u u x = 1 := by simp [connectedAt,self_link]
  simp only [hd,sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
  by_cases h : Fintype.card (Pair V) = 0
  · let _ := Fintype.card_eq_zero_iff.mp h
    rw [h,Nat.cast_zero,zero_mul]
    simpa only [sum_of_isEmpty,cluster] using hh
  rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr h)]
  exact hh

lemma linked_pair (hn : 2 ≤ Fintype.card V) (hm : 4*m ≤ Fintype.card V) :
    draws (fun x : Graph V => avg (linkedEdge x)) m 0 ≤ 1/(Fintype.card V-1:ℝ) := by
  have := pair_nonempty hn
  have hh : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hp : 0 < (Fintype.card V:ℝ) := by linarith
  have hs : 0 < (Fintype.card V-1:ℝ) := by linarith
  have h : draws (fun x : Graph V => ∑ u, cluster u x) m 0 ≤ Fintype.card V * (2:ℝ) := by
    rw [draws_sum]
    exact (sum_le_sum fun u _ => sparse_reach hn hm u).trans_eq (by simp)
  simp only [cluster_total,draws_add,draws_mul,draws_const] at h
  rw [le_div_iff₀ hs]
  apply le_of_mul_le_mul_left _ hp
  linarith only [h]


def proper (x : Graph V) (c : V → Fin q) := ∀ e ∈ x, c e.val.1 ≠ c e.val.2

lemma proper_iff (x : Graph V) (c : V → Fin q) : proper x c ↔ cost q x c = 0 := by
  induction x using Multiset.induction_on with
  | empty => simp [proper,cost]
  | cons a x ih =>
    rw [cost_cons,Nat.add_eq_zero_iff,← ih]
    simp [proper]

lemma feasible_iff [NeZero q] (x : Graph V) :
    opt q x ≤ 0 ↔ ∃ c : V → Fin q, proper x c := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := exists_opt q x
    exact ⟨c,(proper_iff _ _).mpr (hc.trans (by omega))⟩
  · rintro ⟨c,hc⟩
    exact (opt_le q _ c).trans_eq ((proper_iff _ _).mp hc)

lemma bipartite_extension (x : Graph V) (e : Pair V) :
    feasible 2 0 x - linkedEdge x e ≤ feasible 2 0 (e ::ₘ x) := by
  by_cases h : opt 2 x ≤ 0
  · by_cases hl : linked x e.val.1 e.val.2
    · rw [linkedEdge,connectedAt,ite_eq_left hl]
      refine le_trans ?_ (feasible_nonneg 2 0 _)
      simp [feasible,h]
    obtain ⟨c,hc⟩ := (feasible_iff _).mp h
    have he : opt 2 (e ::ₘ x) ≤ 0 := by
      rw [feasible_iff]
      by_cases hh : c e.val.1 = c e.val.2
      · let τ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
        let d := fun v => if linked x e.val.1 v then τ (c v) else c v
        refine ⟨d,?_⟩
        intro a ha
        rcases Multiset.mem_cons.mp ha with rfl|ha
        · have ht (j : Fin 2) : τ j ≠ j := by
            fin_cases j <;> decide
          simpa only [d,self_link,hl,ite_true,not_false_eq_true,ite_false,hh] using ht (c a.val.2)
        · unfold d
          rw [propext (transport_link a ha e.val.1)]
          split
          · exact τ.injective.ne (hc a ha)
          · exact hc a ha
      refine ⟨c,fun a ha => ?_⟩
      rcases Multiset.mem_cons.mp ha with rfl|ha
      · exact hh
      exact hc _ ha
    simp [feasible,h,he,linkedEdge,connectedAt,hl]
  refine le_trans ?_ (feasible_nonneg 2 0 _)
  rw [feasible,ite_eq_right h]
  exact sub_nonpos.mpr (connected_nn _ _ _)


lemma bipartite_lower (hn : 2 ≤ Fintype.card V) (hm : 4*m ≤ Fintype.card V) :
    1 - m/(Fintype.card V-1:ℝ) ≤ draws (feasible 2 0) m (0 : Graph V) := by
  have := pair_nonempty hn
  induction m with
  | zero =>
    have h₀ := opt_le 2 (0 : Graph V) (fun _ => 0)
    simp [cost] at h₀
    simp [draws,feasible,h₀]
  | succ m ih =>
    have h₀ : 4*m ≤ Fintype.card V := by omega
    have hh := draws_le (fun x : Graph V => avg_le (bipartite_extension x)) m 0
    simp only [avg_sub,avg_const,draws_sub,← draws_succ] at hh
    rw [Nat.cast_succ,add_div]
    linarith only [ih h₀,hh,linked_pair hn h₀]

lemma bipartite_start (hn : 2 ≤ Fintype.card V) (hm : 4*m ≤ Fintype.card V) :
    1/2 ≤ draws (feasible 2 0) m (0 : Graph V) := by
  have hn' : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  refine le_trans ?_ (bipartite_lower hn hm)
  rw [le_sub_comm,div_le_iff₀ (by linarith)]
  have hm' : 4*(m:ℝ) ≤ Fintype.card V := by exact_mod_cast hm
  linarith only [hn',hm']

end SparseColours.Occ
