module

public import CliqueSubdivisions.Arrival

/-! The pivotal bound over a common interval and routing at first success. -/

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {n k : ℕ}

theorem arrives_step {P : EdgeSet n → Prop} {π : Ordering n} {m : Fin (n.choose 2)}
    (h : arrives P π (m.val+1)) : atStep P π m := by
  refine ⟨?_,?_,?_⟩
  · rw [← reveal_step]
    exact h.1
  · rw [← reveal_prior]
    exact h.2 _ (Nat.lt_succ_self _)
  · intro i hi
    rw [← reveal_step]
    exact h.2 _ (Nat.succ_lt_succ hi)

/-- Cost of one step in the uniform permutation experiment. -/
theorem step_bound (P good bad : Finset (Fin n) → Prop) (hP : Monotone P) (m : Fin n) :
    prob uniformOrder (fun π => atStep P π m ∧ good (through π m) ∧ bad (through π m)) ≤
      stepCost P good bad m := by
  have h := Real.le_sqrt_of_sq_le (reverse_bound P hP m good bad)
  have hi : 0 < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by positivity
  rw [stepCost,div_mul_eq_div_div]
  unfold prob uniformOrder
  have hu (A : Prop) : (if A then (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ else 0) =
      (if A then (1:ℝ) else 0) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ := by
    split <;> simp
  simp_rw [hu,← sum_mul,← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ hi.le
  rw [le_div_iff₀ (by positivity),mul_comm]
  convert h using 4

def success (H : SimpleGraph (Fin k)) (D : ℕ) (L : ℕ → ℕ → ℕ) (π : Ordering n) : Prop :=
  ∃ m, arrives (hubs D (demand H D)) π m ∧ arrives (occurs H) π m ∧
    Nonempty (Router (host (reveal π m)) k (L n m)) ∧ Contains H (host (reveal π m)) (L n m)

private theorem ready_success {H : SimpleGraph (Fin k)} {D : ℕ}
    (hH : ∀ i, 2 ≤ deg H i) (ha : Antitone (deg H)) (hd : ∀ i, deg H i ≤ D)
    (L : ℕ → ℕ → ℕ) {m : ℕ} {π : Ordering n}
    (hf : arrives (hubs D (demand H D)) π m)
    (hr : ¬ unready H D (L n m) (reveal π m)) : success H D L π := by
  have h := not_not.mp (fun h => hr ⟨hf.1,h⟩)
  obtain ⟨⟨R⟩,hl⟩ := h
  refine ⟨m,hf,first_target (fun i => host (reveal π i)) H (L n m) m D hH ha R hd hl hf,
    ⟨R⟩,routed _ _ _ ha R ?_⟩
  intro d
  rcases lt_trichotomy d D with h|rfl|h
  · exact hl _ h
  · exact hf.1
  · have hz : demand H d = 0 := by
      unfold demand
      simp [show ∀ i, ¬d ≤ deg H i from fun i => (hd i).trans_lt h |>.not_ge]
    rw [hz]
    exact Nat.zero_le _

private theorem window_bound {H : SimpleGraph (Fin k)} {D : ℕ}
    (hH : ∀ i, 2 ≤ deg H i) (ha : Antitone (deg H)) (hd : ∀ i, deg H i ≤ D)
    (L : ℕ → ℕ → ℕ) (I : Finset (Fin (n.choose 2))) (good : Fin (n.choose 2) → EdgeSet n → Prop) :
    prob uniformOrder (fun π : Ordering n =>
      ∃ m ∈ I, arrives (hubs D (demand H D)) π (m.val+1)) ≤
    prob uniformOrder (success (n := n) H D L) +
      (∑ m ∈ I, stepCost (hubs D (demand H D)) (good m)
        (unready H D (L n (m.val+1))) m) +
      (1 - prob uniformOrder (fun π : Ordering n => ∀ m ∈ I, good m (through π m))) := by
  let P := hubs (n := n) D (demand H D)
  let G (π : Ordering n) := ∀ m ∈ I, good m (through π m)
  let A (π : Ordering n) := ∃ m ∈ I, arrives P π (m.val+1)
  let R (m : Fin (n.choose 2)) (π : Ordering n) :=
    atStep P π m ∧ good m (through π m) ∧ unready H D (L n (m.val+1)) (through π m)
  have h := prob_add (A := A) (B := fun π => A π ∧ G π) (C := fun π => ¬ G π)
    uniform_nonneg (fun _ hx hn hg => hn ⟨hx,hg⟩)
  rw [prob_not (uniform_sum _)] at h
  refine h.trans (add_le_add_left ?_ _)
  have hu := prob_union (A := fun π => A π ∧ G π) (B := success H D L)
    uniform_nonneg I R (by
      rintro π ⟨⟨m,hm,hf⟩,hg⟩ hs
      refine ⟨m,hm,arrives_step hf,hg m hm,?_⟩
      rw [← reveal_step]
      exact by_contra fun hr => hs (ready_success hH ha hd L hf hr))
  exact hu.trans (add_le_add_right (sum_le_sum fun m _ =>
    step_bound _ _ _ (hubs_mono _ _) m) _)

theorem first_success (H : SimpleGraph (Fin k)) (D : ℕ)
    (hH : ∀ i, 2 ≤ deg H i) (ha : Antitone (deg H)) (hd : ∀ i, deg H i ≤ D)
    (hD : 4 ≤ D) (hb : 0 < demand H D)
    (B : ∀ n, ℝ → EdgeSet n → Prop) (hm : CoreMoments D B)
    (L : ℕ → ℕ → ℕ) (hp : ProfileControl H D L) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n => ∃ m,
      arrives (hubs D (demand H D)) π m ∧ arrives (occurs H) π m ∧
      Nonempty (Router (host (reveal π m)) k (L n m)) ∧
      Contains H (host (reveal π m)) (L n m))) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    let ε := (1-z)/4
    have hε : 0 < ε := by unfold ε; linarith
    obtain ⟨a,c,h₁,h₂,hc⟩ := compact_capture hD hb hm hε
    obtain ⟨good,hg,hpiv⟩ := hp a c ε h₁ h₂ hε
    filter_upwards [hc,hg,hpiv.eventually_lt_const hε] with n hi hj hk
    change z < prob uniformOrder (success (n := n) H D L)
    have hw := window_bound hH ha hd L (steps n D a c) (good n)
    have : z < 1 - 3 * ε := by unfold ε; linarith
    linarith
  · intro z hz
    exact Eventually.of_forall fun _ => (prob_one uniform_nonneg (uniform_sum _) _).trans_lt hz

end

end CliqueSubdivisions
