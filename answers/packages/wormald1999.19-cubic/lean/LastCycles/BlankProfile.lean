module

public import LastCycles.OpenPerimeter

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

def baseline (d : ℕ) (q : A → ℕ) (x : ℝ) := ∏ v, poisson (d+1-q v) x

lemma baseline_raise (q : A → ℕ) (v : A) (d : ℕ) (x : ℝ) :
    baseline d (raise q v) x =
      (∏ u ∈ univ.erase v, poisson (d+1-q u) x) * poisson (d+1-q v-1) x := by
  rw [baseline,← prod_erase_mul _ _ (mem_univ v)]
  congr 1
  · refine prod_congr rfl fun u hu => ?_
    rw [raise,ite_eq_right (mem_erase.mp hu).1,add_zero]
  rw [raise,ite_eq_left rfl,Nat.sub_sub]

lemma baseline_step (q : A → ℕ) (d : ℕ) (x : ℝ) :
    HasDerivAt (baseline d q)
      (-(Fintype.card A:ℝ)*baseline d q x + ∑ u, baseline d (raise q u) x) x := by
  have hh := HasDerivAt.fun_finsetProd (u:=univ) (f:=fun v => poisson (d+1-q v))
    (f':=fun v => poisson (d+1-q v-1) x-poisson (d+1-q v) x)
    (fun v _ => poisson_deriv _ x)
  refine hh.congr_deriv ?_
  simp only [smul_eq_mul,mul_sub,← baseline_raise,
    prod_erase_mul _ (fun u => poisson (d+1-q u) x) (mem_univ _),
    sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  unfold baseline
  ring

lemma baseline_bad (d : ℕ) (h : ¬∀ v, q v ≤ d) (x : ℝ) : baseline d q x = 0 := by
  obtain ⟨v,hv⟩ := not_forall.mp h
  apply prod_eq_zero (mem_univ v)
  rw [Nat.sub_eq_zero_of_le (show d+1 ≤ q v by omega),poisson_zero]

lemma uncharged_none (h : ∀ v, 0 < q v) : charged q = univ := by
  ext
  simp [charged,h]

lemma blank_profile (hr : flow d R) (hq : ∀ v, 0 < q v) (hx : 0 ≤ x) :
    R ∅ q x = baseline d q x := by
  induction hy : room d q using Nat.strong_induction_on generalizing q x with
  | ind n ih =>
    by_cases h : ∀ v, q v ≤ d
    · refine scalar_unique (b:=input R d ∅ q) ?_ (fun _ hz => hr.diff _ _ hz) ?_ hx
      · rw [hr.start _ h,ite_eq_left rfl,baseline]
        exact (prod_eq_one (fun v _ => poisson_one (show 1 ≤ d+1-q v by
          have := h v; omega))).symm
      intro y hz
      refine (baseline_step q d y).congr_deriv ?_
      have hh (v : A) (_ : v ∈ univ) :
          R ∅ (raise q v) y = baseline d (raise q v) y :=
        ih _ ((room_raise h v).trans_eq hy) (fun u => (hq u).trans_le (raise_le _ _ _)) hz rfl
      rw [input,uncharged_none hq,card_univ,sum_empty,mul_zero,add_zero,sum_congr rfl hh]
    rw [hr.zero ∅ h,baseline_bad d h]

end LastCycles
