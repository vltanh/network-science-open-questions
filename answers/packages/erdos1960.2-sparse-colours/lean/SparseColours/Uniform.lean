module

public import SparseColours.Summation

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

namespace Frame

variable (p : Frame V)
variable {δ : ℝ}

lemma cover (r : ℕ) (u : V) (x : Graph V) :
    p.live r u x * p.D r x ≤ p.loss r (incident u) x + p.neighbourLoss r u x +
      p.witness r u x := by
  unfold live
  split
  · rename_i h
    let U := neighbours u (removed (incident u) x)
    let y := rest (incident u) x
    have hy : opt p.q y ≤ r := (opt_mono p.q (rest_le _ _)).trans h.1.le
    have hs := (opt_mono p.q (rest_le (meets U) y)).trans hy
    have hb : degree (incident u) y = 0 ∧ ¬(clean u U y ∧ opt p.q (foldGraph u U y) ≤ r) :=
      ⟨no_rest_hits _ _,fun hc =>
        (not_le.mpr (p.active_obstruction h.1 h.2 rfl hc.1)) hc.2⟩
    change 1 * p.D r x ≤ p.loss r (incident u) x + p.loss r (meets U) y + p.failure r u U y
    rw [failure,ite_eq_left hb,paid,ite_eq_left hs,loss,ite_eq_left h.1.le,
      loss,ite_eq_left hy]
    unfold y
    exact le_of_eq (by ring)
  · rw [zero_mul]
    exact add_nonneg (add_nonneg (p.loss_nn _ _ _) (p.loss_nn _ _ _)) (p.witness_nn _ _ _)

def constant (A : ℝ) := 1 + (Real.exp A * A +
  Real.exp (Real.exp (A+1)*A) * (2*A) + Real.exp (growthRate A*A) * cap A)

lemma constant_ge {A : ℝ} (h : 0 ≤ A) : 1 ≤ constant A := by
  have hc := cap_nn h
  unfold constant
  exact le_add_of_nonneg_right (by positivity)

lemma self_bound (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    p.M ≤ constant p.A * p.scale δ := by
  have := p.inhabited
  obtain ⟨r,hr⟩ := p.M_attained
  have he : mass p.L (p.bill r) = avg (fun u => mass p.L
      (fun x => p.live r u x * p.D r x)) := by
    rw [← mass_avg p.L (fun x u => p.live r u x * p.D r x)]
    simp only [avg_mul,p.live_avg]
    rfl
  have hh := avg_le (fun u => mass_le p.L (p.cover r u))
  simp only [mass_add,avg_add] at hh
  have hn := avg_le (p.all_neighbours r)
  rw [avg_const] at hn
  rw [hr,he]
  refine hh.trans ((add_le_add (add_le_add (p.root_erasure r) hn)
    (p.all_witness r hδ h₁)).trans ?_)
  have hm := show p.variation ≤ p.scale δ from (le_add_of_nonneg_left p.h0).trans (p.scale_Q hδ)
  have ha := p.apos
  unfold constant
  linarith only [p.scale_nn hδ,
    mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ Real.exp p.A * p.A),
    mul_le_mul_of_nonneg_left hm
      (by positivity : 0 ≤ Real.exp (Real.exp (p.A+1)*p.A) * (2*p.A))]


def cut (A : ℝ) := 1 / (2 * constant A)

lemma cut_pos {A : ℝ} (h : 0 ≤ A) : 0 < cut A := by
  have := constant_ge h
  exact one_div_pos.mpr (by linarith)

lemma cut_le {A : ℝ} (h : 0 ≤ A) : cut A ≤ 1 := by
  have := constant_ge h
  exact div_le_one_of_le₀ (by linarith) (by linarith)

def coefficient (A : ℝ) := 2 * constant A * (top (cut A) + 1)

lemma coefficient_pos {A : ℝ} (h : 0 ≤ A) : 0 < coefficient A := by
  have hc := zero_lt_one.trans_le (constant_ge h)
  have := top_nn (cut_pos h)
  unfold coefficient
  positivity

lemma max_bound : p.M ≤ coefficient p.A * p.Q := by
  have hc := zero_lt_one.trans_le (constant_ge p.apos.le)
  have he : constant p.A * cut p.A = 1 / 2 := by
    unfold cut
    field_simp
  have hm := p.self_bound (cut_pos p.apos.le) (cut_le p.apos.le)
  unfold coefficient
  unfold scale at hm
  linarith only [hm,congrArg (fun y : ℝ => y * p.M) he]

end Frame

open SparseColours.Occ.Frame

/-- Occupation charged to the increments of a monotone observable
while the graph still admits a colouring within budget. -/
theorem increasing_occupation (Γ : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      ∀ W : Multiset (Pair V) → ℝ, Monotone W → 0 ≤ W 0 →
      (∑ m ∈ Finset.range (L+1), draws (fun x => activity q r x * W x) m 0) ≤
        K * (W 0 + ∑ m ∈ Finset.range L, draws (fun x =>
          avg fun e => if opt q (e ::ₘ x) ≤ r then W (e ::ₘ x) - W x else 0) m 0) := by
  let A := 2*(Γ:ℝ)+1
  have ha : 1 ≤ A := by unfold A; simp
  refine ⟨coefficient A,coefficient_pos (zero_le_one.trans ha),?_⟩
  intro V _ hn q _ hq r L hL W hw h0
  have hn' : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hp : (0:ℝ) < Fintype.card V := by linarith
  have h : ((L+1:ℕ):ℝ) * (2 / Fintype.card V) ≤ A := by
    have hl : (L:ℝ) ≤ Γ * (Fintype.card V:ℝ) := by exact_mod_cast hL
    rw [Nat.cast_succ,← mul_div_assoc, div_le_iff₀ hp]
    unfold A
    linarith only [hn',hl]
  let p : Frame V := ⟨hn,q,hq,L+1,A,r,W,ha,h,hw,h0⟩
  have hm := (p.bill_bound r).trans p.max_bound
  unfold bill Q variation inc D at hm
  simpa only [p,le_refl,ite_true,Nat.succ_sub_one,mass] using hm

end SparseColours.Occ
