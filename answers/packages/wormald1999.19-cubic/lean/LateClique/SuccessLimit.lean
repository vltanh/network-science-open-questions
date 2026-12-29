module

public import LateClique.RemainderLimit

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {d k n m j i : ℕ} {η : ℝ}
    {S T : Finset (Fin n)} {G : Graph (Fin n)}
variable {C K B x : ℝ}
open Filter Topology
variable {l : Filter ℕ} {L : ℝ}

lemma exterior_tendsto (hl : l ≤ atTop) (he : ∀ᶠ n in l, Even (d*(n-k))) :
    Tendsto (fun n => n-k) l (evenOrders d) := by
  refine tendsto_inf.mpr ⟨?_,tendsto_principal.mpr he⟩
  apply Tendsto.mono_left _ hl
  exact tendsto_atTop.mpr fun i => (eventually_ge_atTop (i+k)).mono fun n hn => by omega

lemma isolated_count_limit (hl : l ≤ atTop) (he : ∀ᶠ n in l, Even (d*(n-k)))
    (ht : Tendsto (fun m : ℕ => costScale d (m+k)^k *
      process d (smallFinish d (leftSide k m))) (evenOrders d) (𝓝 L)) :
    Tendsto (fun n : ℕ => (log n)^(k*(d-1)) *
      finalMean (V:=Fin n) d (successNumber d k)) l (𝓝 (L/k.factorial)) := by
  have hh := ((choose_limit k).mono_left hl).mul (ht.comp (exterior_tendsto hl he))
  rw [one_div,inv_mul_eq_div] at hh
  refine hh.congr' ?_
  filter_upwards [(eventually_gt_atTop k).filter_mono hl] with n hn
  have hp : 0 < n := by omega
  simp only [Function.comp_apply,mean_successes,Nat.sub_add_cancel hn.le,costScale]
  rw [Nat.mul_comm k,pow_mul,mul_pow]
  field_simp

def conditionedEvent (n d : ℕ) (Q : Graph (Fin n) → Prop) :=
  process d (fun G => Q G ∧ disconnected G)

def conditionedShape (n d k : ℕ) (Q : Graph (Fin n) → Prop) :=
  process d (fun G => Q G ∧ leadingShape d k G)

lemma event_limit (hl : l ≤ atTop) (hd : 3 ≤ d) (hk : 1 ≤ k) (hL : 0 < L)
    (Q : ∀ n, Graph (Fin n) → Prop) (hq : ∀ᶠ n in l, sourceEvent d k (Q n))
    (ht : Tendsto (fun n : ℕ => (log n)^(k*(d-1)) *
      finalMean (V:=Fin n) d (successNumber d k)) l (𝓝 L)) :
    Tendsto (fun n : ℕ => conditionedEvent n d (Q n) * (log n)^(k*(d-1))) l (𝓝 L) ∧
    Tendsto (fun n : ℕ => conditionedShape n d k (Q n) / conditionedEvent n d (Q n)) l (𝓝 1) := by
  obtain ⟨η,hη,hr⟩ := cut_remainder_limit hd k
  have hb := hr.mono_left hl
  have hlower := ht.sub (hb.const_mul 2)
  have hupper := ht.add hb
  rw [mul_zero,sub_zero] at hlower
  rw [add_zero] at hupper
  let D := k*(d-1)
  have hs : ∀ᶠ n : ℕ in l,
      (log n)^D * finalMean (V:=Fin n) d (successNumber d k) -
        2*((log n)^D * finalMean (V:=Fin n) d (remainder k η)) ≤
      conditionedShape n d k (Q n) * (log n)^D ∧
      conditionedShape n d k (Q n) * (log n)^D ≤ conditionedEvent n d (Q n) * (log n)^D ∧
      conditionedEvent n d (Q n) * (log n)^D ≤
      (log n)^D * finalMean (V:=Fin n) d (successNumber d k) +
        (log n)^D * finalMean (V:=Fin n) d (remainder k η) := by
    filter_upwards [hq,(eventually_ge_atTop (4*k)).filter_mono hl,
      (eventual_linear (2*k) hη).filter_mono hl] with n hh hn hh'
    obtain ⟨h₁,h₂,h₃⟩ := shape_sandwich hh hk hn hh'
    have hp := pow_nonneg (Real.log_natCast_nonneg n) D
    unfold conditionedEvent conditionedShape
    exact ⟨by linarith only [mul_le_mul_of_nonneg_right h₁ hp],
      mul_le_mul_of_nonneg_right h₂ hp,
      by linarith only [mul_le_mul_of_nonneg_right h₃ hp]⟩
  have hE := tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
    (hs.mono fun _ h => h.1.trans h.2.1) (hs.mono fun _ h => h.2.2)
  have hS := tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
    (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2.1.trans h.2.2)
  have h := hS.div hE hL.ne'
  rw [div_self hL.ne'] at h
  refine ⟨hE,h.congr' ?_⟩
  filter_upwards [(log_nat_large.eventually_gt_atTop 0).filter_mono hl] with n hn
  exact mul_div_mul_right _ _ (pow_ne_zero D hn.ne')

end LateClique
