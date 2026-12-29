module

public import DiameterThree.Paths

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DiameterThree

open Matrix

variable {V : Type} [Fintype V]

def leaves (H : SimpleGraph V) (i : V) : ℝ := if H.degree i = 1 then 1 else 0

def incident (H : SimpleGraph V) (i : V) : ℝ := if H.degree i = 0 then 0 else 1

def portCount (H : SimpleGraph V) (i : V) := #((H.neighborFinset i).filter fun j => H.degree j = 1)

def share (H : SimpleGraph V) (i : V) : ℝ := 1 / (max 2 (portCount H i) : ℕ)

def leafMass (H : SimpleGraph V) (i : V) : ℝ :=
  if H.degree i = 1 then (edge H *ᵥ share H) i else 0

def wt (H : SimpleGraph V) := 1 - incident H + leafMass H

def theta (H : SimpleGraph V) := edge H *ᵥ wt H

def slack (H : SimpleGraph V) := (#H.edgeFinset : ℝ) + total (wt H) - Fintype.card V

def load (H : SimpleGraph V) := leaves H + (edge H *ᵥ (1 - leaves H))

variable (H : SimpleGraph V)

lemma w_neighbor {u v : V} (he : H.Adj u v) (hd : H.degree u = 1) :
    leafMass H u = share H v := by
  have e : H.neighborFinset u = {v} := by
    ext j
    rw [SimpleGraph.mem_neighborFinset,mem_singleton]
    exact ⟨fun h => (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hd).unique h he,
      by rintro rfl; exact he⟩
  simp [leafMass, hd, edge_vec, e]

lemma leaf_range (i : V) :
    0 ≤ leafMass H i ∧ 2*leafMass H i ≤ incident H i := by
  by_cases a : H.degree i = 1
  · obtain ⟨j,h⟩ := (H.degree_pos_iff_exists_adj i).mp (by omega)
    rw [w_neighbor H h a]
    have e : 2 ≤ (↑(max 2 (portCount H j)) : ℝ) := by exact_mod_cast le_max_left _ _
    simp [share, incident, a]
    push_cast at e
    rw [← div_eq_mul_inv]
    exact (div_le_one (by linarith)).mpr e
  · simp [leafMass,a,incident]; split <;> simp

lemma weights (i : V) :
    0 ≤ wt H i ∧ wt H i ≤ 1 ∧ wt H i * (1-wt H i) ≥ leafMass H i / 2 := by
  have ⟨a,b⟩ := leaf_range H i
  unfold wt
  simp only [Pi.add_apply,Pi.sub_apply,Pi.one_apply]
  by_cases c : H.degree i = 0
  · simp [leafMass,incident,c]
  simp only [incident,c,ite_false] at b ⊢
  constructor
  · linarith
  constructor
  · linarith
  · nlinarith

lemma theta_eq (i : V) :
    theta H i = (portCount H i : ℝ) * share H i := by
  rw [theta,edge_vec]
  unfold portCount
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun j h => ?_
  have t := (H.mem_neighborFinset _ _).mp h
  have p := t.degree_pos_right
  have g : H.degree j ≠ 0 := by omega
  simp only [wt,Pi.add_apply,Pi.sub_apply,Pi.one_apply,incident,g,ite_false,sub_self,zero_add]
  split
  · exact w_neighbor H t.symm ‹_›
  · simp [leafMass, *]


lemma pc (i : V) : portCount H i ≤ H.degree i :=
  (card_filter_le _ _).trans (by simp)

lemma theta_range (i : V) :
    0 ≤ theta H i ∧ theta H i ≤ 1 - wt H i ∧
    (theta H i = 0 ∨ 1/2 ≤ theta H i) ∧
    2*incident H i ≤ load H i + 2*theta H i := by
  have eq : load H i = leaves H i + ((H.degree i : ℝ) - portCount H i) := by
    have z : (edge H *ᵥ leaves H) i = portCount H i := by
      rw [edge_vec]
      simp [leaves,portCount]
    simp [load,mulVec_sub,edge_row,z]
  have a := pc H i
  have b : (portCount H i : ℝ) ≤ H.degree i := by exact_mod_cast a
  rw [eq,theta_eq]
  have e : 2 ≤ (portCount H i : ℝ) → (portCount H i : ℝ) * share H i = 1 := by
    intro t
    simp only [share,Nat.cast_max,Nat.cast_ofNat,max_eq_right t]
    rw [mul_one_div, div_self (by linarith)]
  have w := (weights H i).2.1
  by_cases u : 2 ≤ portCount H i
  · rw [e (by exact_mod_cast u)]
    have q : H.degree i ≠ 0 := by omega
    have r : H.degree i ≠ 1 := by omega
    norm_num [leaves,incident,q,wt,leafMass,r]; omega
  have z := leaf_range H i
  have s : share H i = 1/2 := by simp only [share, max_eq_left (le_of_not_ge u),Nat.cast_ofNat]
  rw [s]
  by_cases v : portCount H i = 0
  · simp only [v,Nat.cast_zero,zero_mul]
    by_cases f : H.degree i = 0
    · norm_num [incident,leaves,f,wt,leafMass]
    by_cases g : H.degree i = 1
    · norm_num [incident,leaves,g]; linarith
    have y : (2:ℝ) ≤ H.degree i := by exact_mod_cast (show 2 ≤ H.degree i by omega)
    norm_num [incident,leaves,f,g]; constructor <;> omega
  have p : portCount H i = 1 := by omega
  have f : H.degree i ≠ 0 := by omega
  have y : (1:ℝ) ≤ H.degree i := by exact_mod_cast (show 1 ≤ H.degree i by omega)
  by_cases g : H.degree i = 1
  · norm_num [p,leaves,incident,g,wt] at z ⊢; linarith
  have j : (2:ℝ) ≤ H.degree i := by exact_mod_cast (show 2 ≤ H.degree i by omega)
  norm_num [p,leaves,incident,g,f,wt,leafMass]; omega


lemma edge_total : total (edge H *ᵥ 1) = 2 * (#H.edgeFinset : ℝ) := by
  simp only [total,edge_row]
  exact_mod_cast H.sum_degrees_eq_twice_card_edges

lemma weighted_degree (i : V) :
    ((edge H *ᵥ 1) i) * wt H i = leafMass H i ∧
    ((edge H *ᵥ 1) i) * leaves H i = leaves H i := by
  rw [edge_row]
  by_cases a : H.degree i = 0
  · simp [leaves, leafMass, a]
  by_cases b : H.degree i = 1
  · simp [leaves, wt, incident, b]
  simp [leaves,wt,incident,leafMass,a,b]

lemma theta_total : total (theta H) = total (leafMass H) := by
  rw [← onesDot, theta, flipDot (edge_sym H)]
  exact sum_congr rfl fun i _ => (weighted_degree H i).1

lemma mass_edges : total (leafMass H) ≤ #H.edgeFinset := by
  have a : ∀ i, 2 * leafMass H i ≤ (edge H *ᵥ 1) i := by
    intro i
    apply (leaf_range H i).2.trans
    rw [edge_row]
    unfold incident
    split
    · positivity
    · exact_mod_cast (show 1 ≤ H.degree i by omega)
  have z : 2 * total (leafMass H) ≤ total (edge H *ᵥ 1) := by
    unfold total; rw [mul_sum]; exact sum_le_sum fun i _ => a i
  rw [edge_total] at z
  linarith

lemma load_total : total (load H) = 2 * (#H.edgeFinset : ℝ) := by
  have z : total (edge H *ᵥ leaves H) = total (leaves H) := by
    rw [← onesDot,flipDot (edge_sym H)]
    exact sum_congr rfl fun i _ => (weighted_degree H i).2
  rw [load,total_add,mulVec_sub,total_sub,z,edge_total]
  ring


def extra (H : SimpleGraph V) := load H + (2:ℝ) • theta H - (2:ℝ) • incident H

lemma extra_pos : 0 ≤ extra H := by
  intro i
  exact sub_nonneg.mpr (theta_range H i).2.2.2

lemma extra_total : total (extra H) = 2 * slack H := by
  rw [extra,total_sub,total_add,total_mul,total_mul,load_total,theta_total,slack,wt,
    total_add,total_sub,show total (1:V → ℝ) = Fintype.card V by simp [total]]
  ring

lemma slack_pos : 0 ≤ slack H := by
  have h : 0 ≤ total (extra H) := sum_nonneg fun i _ => extra_pos H i
  linarith [extra_total H]

lemma theta_cost : wt H ⬝ᵥ theta H ≤ theta H ⬝ᵥ theta H ∧
    total (leafMass H) ≤ 2 * (theta H ⬝ᵥ theta H) := by
  rw [← theta_total,dotProduct,dotProduct, total,mul_sum]
  constructor <;> refine sum_le_sum (fun i _ => ?_) <;>
    obtain ⟨a,b,c,_⟩ := theta_range H i <;> rcases c with c | c <;> nlinarith

lemma wtpos : 0 ≤ wt H := fun i => (weights H i).1

lemma wtone : wt H ≤ 1 := fun i => (weights H i).2.1

lemma qt : total (leafMass H) ≤ 2 * (wt H ⬝ᵥ (1-wt H)) := by
  rw [total,dotProduct,mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  simp only [Pi.sub_apply,Pi.one_apply]
  linarith [(weights H i).2.2]


lemma traffic_real (c : V → ℝ) (hc : 0 ≤ c) (b : ℝ) (hb : 0 ≤ b)
    (hu : c ≤ b • (1 : V → ℝ)) :
    c ⬝ᵥ edge H *ᵥ c ≤ 2*b * (incident H ⬝ᵥ c - theta H ⬝ᵥ c) + 2*b^2 * slack H := by
  have u (i : V) : c i ≤ b := by simpa using hu i
  have k : c ⬝ᵥ edge H *ᵥ c ≤ b * (load H ⬝ᵥ c) := by
    rw [load, add_dotProduct, ← flipDot (edge_sym H), dotProduct,dotProduct,dotProduct,
      ← sum_add_distrib,mul_sum]
    refine sum_le_sum fun i _ => ?_
    have e := (edge_good H).pos hc i
    change 0 ≤ _ at e
    simp only [Pi.sub_apply,Pi.one_apply,leaves]
    split
    · have j := (edge_good H).mono hu i
      rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,edge_row,‹H.degree i = 1›,
        Nat.cast_one,mul_one] at j
      have a := hc i
      change 0 ≤ c i at a
      nlinarith only [mul_le_mul_of_nonneg_left j a]
    · nlinarith only [mul_le_mul_of_nonneg_right (u i) e]
  have z := dotLE (extra_pos H) hu
  rw [dotProduct_smul,smul_eq_mul,dotOnes,extra_total] at z
  unfold extra at z
  rw [sub_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,
    smul_eq_mul] at z
  linarith only [k, mul_le_mul_of_nonneg_left z hb]

lemma edge_budget (c : V → ℝ) (b : ℝ) (hu : c ≤ b • (1 : V → ℝ)) :
    total (edge H *ᵥ c) ≤ 2*b * (#H.edgeFinset : ℝ) := by
  have k : total (edge H *ᵥ c) ≤ total (edge H *ᵥ (b • (1:V → ℝ))) :=
    sum_le_sum fun i _ => (edge_good H).mono hu i
  rw [mulVec_smul,total_mul,edge_total] at k
  linarith

end DiameterThree
