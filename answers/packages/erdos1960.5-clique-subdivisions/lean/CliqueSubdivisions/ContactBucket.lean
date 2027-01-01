module

public import CliqueSubdivisions.ContactSwap

@[expose] public section

namespace CliqueSubdivisions.Contact

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Cyclic Simplicity

variable {n : ℕ} {S T : EdgeSet n} {C : Finset (Fin n)} {x y u v : Fin n}

lemma same_surplus (hT : T ∈ bucket S) : coreSurplus T = coreSurplus S := by
  have he : coreSize T = coreSize S := congrArg card (same_verts hT)
  have hm : size T = size S := congrArg (·.2.1) ((bucket_mem _ _).mp hT)
  have := profile_eq T
  have := profile_eq S
  omega

lemma bucket_excess (hx : x ∈ verts S) :
    coreSize S * (∑ T ∈ bucket S, excessAt T x) = (bucket S).card * coreSurplus S := by
  calc
    _ = ∑ _i ∈ verts S, ∑ T ∈ bucket S, excessAt T x := by
      rw [sum_const,smul_eq_mul]; rfl
    _ = ∑ i ∈ verts S, ∑ T ∈ bucket S, excessAt T i :=
      sum_congr rfl fun _ hi => swap_sum hx hi
    _ = _ := by
      rw [sum_comm,sum_eq_card_nsmul (b := coreSurplus S),smul_eq_mul]
      intro T hT
      rw [← same_verts hT]
      exact same_surplus hT

lemma same_cluster (hT : T ∈ bucket S) (v : Fin n) : cluster T v = cluster S v := by
  have ho : outside (verts T) T = outside (verts S) S :=
    congrArg (·.2.2) ((bucket_mem _ _).mp hT)
  ext j
  rw [mem_cluster,mem_cluster,ho]

lemma bad_witness (hT : T ∈ bucket S) (hv : v ∈ badContact T) :
    ∃ r ∈ cluster S v ∩ verts S, 1 ≤ excessAt T r := by
  obtain ⟨r,hr,he⟩ := (mem_filter.mp hv).2
  obtain ⟨hc,hd⟩ := mem_filter.mp hr
  rw [same_cluster hT] at he
  refine ⟨r,mem_inter.mpr ⟨he,?_⟩,?_⟩
  · rw [← same_verts hT]
    exact hc
  · unfold excessAt verts
    omega

lemma bad_cyclic (hT : T ∈ bucket S) (hv : v ∈ badContact T) : v ∈ cyc S := by
  obtain ⟨r,hr,_⟩ := bad_witness hT hv
  obtain ⟨he,hc⟩ := mem_inter.mp hr
  exact (cyc_iff S _).mpr ⟨r,hc,he⟩

lemma root_bound (S : EdgeSet n) (v : Fin n) :
    coreSize S * (∑ T ∈ bucket S, if v ∈ badContact T then 1 else 0) ≤
      if v ∈ cyc S then (bucket S).card * coreSurplus S else 0 := by
  by_cases hv : v ∈ cyc S
  · rw [ite_eq_left hv]
    obtain ⟨r,hr,he⟩ := (cyc_iff S v).mp hv
    rw [← bucket_excess (S := S) (x := r) hr]
    apply Nat.mul_le_mul_left
    apply sum_le_sum
    intro T hT
    split
    · rename_i hb
      obtain ⟨u,hu,hd⟩ := bad_witness hT hb
      rw [uniq_core S v r (mem_inter.mpr ⟨he,hr⟩) u hu]
      exact hd
    exact Nat.zero_le _
  rw [ite_eq_right hv,sum_eq_zero,mul_zero]
  intro T hT
  exact ite_eq_right fun hb => hv (bad_cyclic hT hb)

end

end CliqueSubdivisions.Contact

namespace CliqueSubdivisions

open Finset Simplicity Contact
open scoped Classical BigOperators

variable {n : ℕ}

theorem bad_contact_bucket (S : EdgeSet n) :
    coreSize S * (∑ T ∈ Simplicity.bucket S, (badContact T).card) ≤
      (Simplicity.bucket S).card * coreSurplus S * (cyc S).card := by
  calc
    _ = ∑ v : Fin n, coreSize S *
          (∑ T ∈ bucket S, if v ∈ badContact T then 1 else 0) := by
      rw [← mul_sum,sum_comm]
      simp only [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id]
    _ ≤ ∑ v : Fin n, if v ∈ cyc S then (bucket S).card * coreSurplus S else 0 :=
      sum_le_sum fun v _ => root_bound S v
    _ = _ := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_comm]

end CliqueSubdivisions
