module

public import SparseColours.Degree

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

namespace Frame

variable (p : Frame V)
variable {J K : ℝ}

def loss (r : ℕ) (b : Pair V → Bool) (x : Graph V) : ℝ :=
  if opt p.q x ≤ r then p.D r x - p.D r (rest b x) else 0

lemma loss_nn (r : ℕ) (b : Pair V → Bool) (x : Graph V) :
    0 ≤ p.loss r b x := by
  unfold loss
  split
  · exact sub_nonneg.mpr (p.mono r (rest_le b x))
  · exact le_rfl

lemma loss_increment (r : ℕ) (b : Pair V → Bool) (x : Graph V) (e : Pair V)
    (he : b e = true) : p.loss r b (e ::ₘ x) ≤ p.loss r b x + p.inc r x e := by
  by_cases h : opt p.q (e ::ₘ x) ≤ r
  · have hh := (opt_mono p.q (Multiset.le_cons_self x e)).trans h
    rw [loss,loss,inc,ite_eq_left h,ite_eq_left h,ite_eq_left hh,(incident_step _ he x).2.1]
    exact le_of_eq (by ring)
  · rw [loss,ite_eq_right h]
    exact add_nonneg (p.loss_nn _ _ _) (p.inc_nn _ _ _)

lemma erasure (r : ℕ) (b : Pair V → Bool)
    (hk : p.L * rate b ≤ K) :
    mass p.L (p.loss r b) ≤
      Real.exp K * (p.L * mass (p.L-1) fun x => avg fun e => flag b e * p.inc r x e) := by
  have hz (x : Graph V) (h : degree b x = 0) : p.loss r b x = 0 := by
    simp [loss,rest_zero b h]
  have hnn (x : Graph V) (e : Pair V) : 0 ≤ flag b e * p.inc r x e :=
    mul_nonneg (flag_nn _ _) (p.inc_nn _ _ _)
  exact (losses b p.L (p.inc r) (p.loss_nn r b) (p.inc_nn r) hz (p.loss_increment r b)).trans
    (mul_le_mul (Real.exp_le_exp.mpr hk) (mass_mark p.L hnn)
      (mass_nonneg _ (mark_nonneg hnn)) (Real.exp_pos _).le)

lemma average_erasure {I : Type} [Fintype I] (r : ℕ) (b : I → Pair V → Bool)
    (hk : ∀ a, p.L * rate (b a) ≤ K)
    (hj : ∀ e, p.L * (avg fun a => flag (b a) e) ≤ J) (hj0 : 0 ≤ J) :
    avg (fun a => mass p.L (p.loss r (b a))) ≤ Real.exp K * (J * (p.t * p.M)) := by
  refine (avg_le (fun a => p.erasure r (b a) (hk a))).trans ?_
  rw [mul_avg,mul_avg,← mass_avg (p.L-1)
    (fun x a => avg fun e => flag (b a) e * p.inc r x e)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left
    (p.inc_step r) hj0)) (Real.exp_pos _).le
  rw [← mass_mul,← mass_mul]
  apply mass_le
  intro x
  rw [avg_comm,← mul_avg,← mul_avg]
  apply avg_le
  intro e
  rw [avg_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hj e) (p.inc_nn _ _ _)

lemma root_erasure (r : ℕ) :
    avg (fun u => mass p.L (p.loss r (incident u))) ≤
      Real.exp p.A * (p.A * (p.t * p.M)) :=
  p.average_erasure r incident (fun u => by rw [incident_rate p.hn]; exact p.hL)
    (fun e => by rw [incident_prob]; exact p.hL) p.apos.le

lemma touches (U : Finset V) {j : ℕ} (hU : U.card ≤ j) :
    p.L * rate (meets U) ≤ j * p.A := by
  refine (mul_le_mul_of_nonneg_left (meets_rate p.hn U) (Nat.cast_nonneg p.L)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul (by exact_mod_cast hU) p.hL (by positivity) (Nat.cast_nonneg j)

def neighbours (u : V) (s : Graph V) := (s.map (other u)).toFinset

lemma neighbour_size (u : V) (s : Graph V) : (neighbours u s).card ≤ s.card := by
  simpa [neighbours] using Multiset.toFinset_card_le (s.map (other u))

lemma neighbour_flag (u : V) (e : Pair V) (s : Graph V) (a : Pair V) :
    flag (meets (neighbours u (a ::ₘ s))) e ≤
      flag (incident (other u a)) e + flag (meets (neighbours u s)) e := by
  have h : meets (neighbours u (a ::ₘ s)) e = true ↔
      incident (other u a) e = true ∨ meets (neighbours u s) e = true := by
    simp only [neighbours,Multiset.map_cons,Multiset.toFinset_cons,meets,decide_eq_true_eq,
      mem_insert,incident_iff]
    grind
  unfold flag
  split_ifs <;> grind

include p in
lemma other_hit (u : V) (e : Pair V) :
    avg (fun a : Selected (incident u) => flag (incident (other u a.val)) e) ≤
      2 * (2 / (Fintype.card V:ℝ)) := by
  rw [selected_other p.hn u (fun v => flag (incident v) e)]
  have hh : (∑ i, if u ≠ i then flag (incident i) e else 0) ≤
      ∑ i, flag (incident i) e := by
    apply sum_le_sum
    intro i _
    split
    · exact le_rfl
    · exact flag_nn _ _
  refine (div_le_div_of_nonneg_right hh p.nsub.le).trans ?_
  rw [← incident_prob e,avg]
  have hn := p.npos
  have hd := p.nsub
  have hs := sum_nonneg (s:=univ) (fun i _ => flag_nn (incident i) e)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right p.n2 hs]


abbrev Stars (u : V) (j : ℕ) := Fin j → Selected (incident u)

lemma label_count {u : V} {j : ℕ} (ω : Stars u j) :
    (neighbours u (bundle (incident u) ω)).card ≤ j :=
  (neighbour_size _ _).trans_eq (bundle_size _ _)

include p in
lemma neighbour_hit (u : V) (e : Pair V) (j : ℕ) :
    avg (fun ω : Stars u j => flag (meets (neighbours u (bundle (incident u) ω))) e) ≤
      (j:ℝ) * (2 * (2 / Fintype.card V)) := by
  have := root_nonempty p.hn u
  induction j with
  | zero => simp [bundle,neighbours,meets,flag]
  | succ j ih =>
    rw [avg_prepend]
    simp only [bundle_cons]
    refine (avg_le fun a : Selected (incident u) => avg_le fun ω : Stars u j =>
      neighbour_flag u e (bundle (incident u) ω) a.val).trans ?_
    simp only [avg_add,avg_const,Nat.cast_succ,add_mul,one_mul]
    rw [add_comm]
    exact add_le_add ih (p.other_hit u e)

lemma neighbour_erasure (r : ℕ) (u : V) (j : ℕ) :
    avg (fun ω : Stars u j => mass p.L (p.loss r (meets (neighbours u
      (bundle (incident u) ω))))) ≤
    Real.exp (j * p.A) * ((2 * j * p.A) * (p.t * p.M)) := by
  refine p.average_erasure r _ (fun ω => p.touches _ (label_count ω)) (fun e => ?_)
    (by have := p.apos; positivity)
  refine (mul_le_mul_of_nonneg_left (p.neighbour_hit u e j) (Nat.cast_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left p.hL (Nat.cast_nonneg j)]

lemma power_factor (a : ℝ) (j : ℕ) :
    Real.exp (j * a) * (j:ℝ) ≤ Real.exp (a+1)^j := by
  rw [← Real.exp_natCast_mul,mul_add,mul_one,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right zero_le_one)
    (Real.add_one_le_exp _)) (Real.exp_pos _).le

lemma series_mul {a : ℝ} (ha : 0 ≤ a) (c : ℝ) (h : 0 ≤ c) (L : ℕ) :
    ∑ j ∈ range L, term p.A j * (a^j * c) ≤ Real.exp (a*p.A) * c := by
  simp only [← mul_assoc, mul_comm (term p.A _) (_ ^ _),times_term,← sum_mul]
  exact mul_le_mul_of_nonneg_right (series (mul_nonneg ha p.apos.le) L) h

def neighbourLoss (r : ℕ) (u : V) (x : Graph V) :=
  p.loss r (meets (neighbours u (removed (incident u) x))) (rest (incident u) x)

lemma all_neighbours (r : ℕ) (u : V) :
    mass p.L (p.neighbourLoss r u) ≤
    Real.exp (Real.exp (p.A+1)*p.A) * (2*p.A * (p.t * p.M)) := by
  rw [slices (incident u)]
  have ha := p.apos
  have hm := mul_nonneg p.ht p.M_nn
  refine le_trans ?_ (p.series_mul (Real.exp_pos (p.A+1)).le _ (by positivity) p.L)
  apply sum_le_sum
  intro j _
  refine (selection (incident u) p.L j (fun s y => p.loss r (meets (neighbours u s)) y)
    (fun _ _ => p.loss_nn _ _ _)).trans ?_
  rw [incident_rate p.hn]
  refine mul_le_mul (term_mono (by positivity) p.hL _) ((p.neighbour_erasure r u j).trans ?_)
    (avg_nonneg fun ω => mass_nonneg _ (p.loss_nn _ _)) (term_nn ha.le j)
  have hp : 0 ≤ 2 * p.A * (p.t * p.M) := by positivity
  linarith only [mul_le_mul_of_nonneg_right (power_factor p.A j) hp]

end Frame

end SparseColours.Occ
