module

public import LastCycles.Damping

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A : Type} {E F : Finset (A × A)} {a b i : ℕ} {e : A × A} {v : A}
variable [Fintype A] {q : A → ℕ} {R : Profile A} {x : ℝ} {d l j m : ℕ}
open Filter Topology

def rescale (d v e : ℕ) (x : ℝ) := poisson d x ^ e / poisson (d-1) x ^ v

def scaleSlope (d v e : ℕ) (x : ℝ) :=
  (e:ℝ) * logSlope d x - (v:ℝ) * logSlope (d-1) x

lemma rescale_diff (hd : 2 ≤ d) (v e : ℕ) (hx : 0 ≤ x) :
    HasDerivAt (rescale d v e) (scaleSlope d v e x * rescale d v e x) x := by
  have hh := poisson_pos (show 1 ≤ d-1 by omega) hx
  refine ((poisson_power_deriv (by omega : 1 ≤ d) e hx).fun_div
    (poisson_power_deriv (by omega : 1 ≤ d-1) v hx) (by positivity)).congr_deriv ?_
  unfold rescale scaleSlope
  field_simp

omit [Fintype A] in
lemma rescale_birth (hd : 2 ≤ d) (v : ℕ) (he : e ∈ E) (hx : 0 ≤ x) :
    rescale d v #E x * coeff d x = rescale d v #(E.erase e) x := by
  have hp := poisson_pos (by omega : 1 ≤ d) hx
  have ht := card_pos.mpr ⟨e,he⟩
  rw [coeff_eq d hx,rescale,rescale,card_erase_of_mem he,
    show poisson d x ^ #E = poisson d x ^ (#E-1) * poisson d x by
      rw [← pow_succ,Nat.sub_add_cancel ht]]
  field_simp

def normalizedFlow (d : ℕ) (R : Profile A) (E : Finset (A × A))
    (q : A → ℕ) (x : ℝ) :=
  rescale d (Fintype.card A) #E x * R E q x

def damping (d : ℕ) (E : Finset (A × A)) (q : A → ℕ) (x : ℝ) :=
  scaleSlope d (Fintype.card A) #E x - #(charged q)

def forcing (d : ℕ) (R : Profile A) (E : Finset (A × A)) (q : A → ℕ) (x : ℝ) :=
  (∑ v ∈ charged q, normalizedFlow d R E (raise q v) x) +
    ∑ e ∈ E, normalizedFlow d R (E.erase e) (reserve q e) x

lemma forcing_eq (hd : 2 ≤ d) (R : Profile A) (E : Finset (A × A))
    (q : A → ℕ) (hx : 0 ≤ x) :
    forcing d R E q x = rescale d (Fintype.card A) #E x * input R d E q x := by
  rw [forcing,input,mul_add,← mul_assoc,mul_sum,mul_sum]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun e he => ?_)
  rw [rescale_birth hd _ he hx]
  rfl

lemma normalized_deriv (hd : 2 ≤ d) (hr : flow d R) (E : Finset (A × A))
    (q : A → ℕ) (hx : 0 ≤ x) :
    HasDerivAt (normalizedFlow d R E q)
      (damping d E q x * normalizedFlow d R E q x + forcing d R E q x) x := by
  refine ((rescale_diff hd (Fintype.card A) #E hx).fun_mul (hr.diff E q hx)).congr_deriv ?_
  rw [forcing_eq hd _ _ _ hx,normalizedFlow,damping]
  ring

def decay (E : Finset (A × A)) (q : A → ℕ) :=
  (#(charged q):ℝ) + #E - Fintype.card A

lemma damping_limit (hd : 2 ≤ d) (E : Finset (A × A)) (q : A → ℕ) :
    Tendsto (damping d E q) atTop (𝓝 (-decay E q)) := by
  have hp := (((logSlope_limit (by omega : 1 ≤ d)).const_mul (#E:ℝ)).sub
    ((logSlope_limit (by omega : 1 ≤ d-1)).const_mul (Fintype.card A:ℝ))).sub_const
      (#(charged q):ℝ)
  rw [show (#E:ℝ)*(-1)-(Fintype.card A:ℝ)*(-1)-#(charged q) = -decay E q by
    unfold decay; ring] at hp
  exact hp

end LastCycles
