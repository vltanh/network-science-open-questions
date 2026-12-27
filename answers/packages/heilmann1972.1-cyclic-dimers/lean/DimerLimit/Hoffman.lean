module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open Finset

namespace DimerLimit

variable {E I : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Finset I} {A : I → E →L[ℝ] ℝ} {b : I → ℝ} {C ε : ℝ} {i : I}

def Uniform (A : I → E →L[ℝ] ℝ) (S : Finset I) (C : ℝ) :=
  ∀ b : I → ℝ, ∀ ε : ℝ, 0 ≤ ε → (∀ i ∈ S, -ε ≤ b i) →
    (∃ z, ∀ i ∈ S, A i z ≤ b i) → ∃ y, (∀ i ∈ S, A i y ≤ b i) ∧ ‖y‖ ≤ C * ε

theorem first_hit (h : ∃ i ∈ S, b i < 0) {z : E} (good : ∀ i ∈ S, A i z ≤ b i) :
    ∃ i ∈ S, b i < 0 ∧ ∃ y, A i y = b i ∧ ∀ j ∈ S, A j y ≤ b j := by
  classical
  let T := S.filter fun j => b j < 0
  let t (j : I) := b j / A j z
  obtain ⟨a,ha,n⟩ := h
  obtain ⟨i,hi,m⟩ := exists_max_image T t ⟨a,mem_filter.mpr ⟨ha,n⟩⟩
  obtain ⟨p,r⟩ := mem_filter.mp hi
  have nz := (good i p).trans_lt r
  have tp : 0 ≤ t i := (le_div_iff_of_neg nz).mpr (by simpa using r.le)
  have tu : t i ≤ 1 := by simpa using (div_le_iff_of_neg nz).mpr (by simpa using good i p : 1 * A i z ≤ b i)
  refine ⟨i,p,r,t i • z,?_,?_⟩
  · rw [map_smul, smul_eq_mul]
    exact div_mul_cancel₀ _ nz.ne
  intro j hj
  rw [map_smul,smul_eq_mul]
  by_cases c : b j < 0
  · have neg := (good j hj).trans_lt c
    exact (div_le_iff_of_neg neg).mp (m j (mem_filter.mpr ⟨hj,c⟩))
  exact (mul_le_mul_of_nonneg_left (good j hj) tp).trans
    (mul_le_of_le_one_left (le_of_not_gt c) tu)

noncomputable def reduce (A : I → E →L[ℝ] ℝ) (i : I) (v : E) (j : I) :=
  A j - A j v • A i

theorem reduced (v z : E) (j : I) : reduce A i v j z = A j z - A j v * A i z := by
  simp [reduce]

theorem lift_norm {D : ℝ} {f : E →L[ℝ] ℝ} {x v : E} {a : ℝ}
    (u : ‖x‖ ≤ D * ε) (h : |a| ≤ ε) :
    ‖x + (a - f x) • v‖ ≤ (D + (1 + ‖f‖ * D) * ‖v‖) * ε := by
  apply (norm_add_le _ _).trans
  rw [norm_smul]
  have n : ‖a - f x‖ ≤ ε + ‖f‖ * (D * ε) := by
    apply (norm_sub_le _ _).trans
    rw [Real.norm_eq_abs]
    exact add_le_add h ((f.le_opNorm x).trans (mul_le_mul_of_nonneg_left u (norm_nonneg _)))
  exact (add_le_add u (mul_le_mul_of_nonneg_right n (norm_nonneg _))).trans_eq (by ring)

theorem eliminate [DecidableEq I] {v : E} (one : A i v = 1)
    (ih : Uniform (reduce A i v) (S.erase i) C)
    (pe : 0 ≤ ε) (small : ∀ j ∈ S, -ε ≤ b j) (bi : |b i| ≤ ε)
    {z : E} (eq : A i z = b i) (ok : ∀ j ∈ S, A j z ≤ b j)
    (M D : ℝ) (pos : 0 ≤ M) (high : ∀ j ∈ S, |A j v| ≤ M) (d : D = C * (1+M)) :
    ∃ y, (∀ j ∈ S, A j y ≤ b j) ∧
      ‖y‖ ≤ (D + (1 + ‖A i‖ * D) * ‖v‖) * ε := by
  let b' (j) := b j - A j v * b i
  have tiny : ∀ j ∈ S.erase i, -((1+M)*ε) ≤ b' j := by
    intro j hj
    have a := (mem_erase.mp hj).2
    have bound := (le_abs_self (A j v * b i)).trans
      ((abs_mul _ _).le.trans (mul_le_mul (high j a) bi (abs_nonneg _) pos))
    unfold b'
    linarith [small j a]
  have z' : ∀ j ∈ S.erase i, reduce A i v j z ≤ b' j := by
    intro j hj
    rw [reduced,eq]
    unfold b'
    linarith [ok j (mem_erase.mp hj).2]
  obtain ⟨x,hx,n⟩ := ih b' _ (by positivity) tiny ⟨z,z'⟩
  rw [← mul_assoc,← d] at n
  refine ⟨x + (b i - A i x) • v,?_,lift_norm n bi⟩
  intro j hj
  rw [map_add,map_smul,smul_eq_mul]
  by_cases e : j = i
  · rw [e,one]
    linarith
  have r := hx j (mem_erase.mpr ⟨e,hj⟩)
  rw [reduced] at r
  unfold b' at r
  linarith

/-- A uniform error bound for finite systems with fixed linear parts.
The normed space can be infinite dimensional. -/
theorem hoffman (S : Finset I) (A : I → E →L[ℝ] ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ Uniform A S C := by
  classical
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    have per (i : I) : ∃ R : ℝ, 0 ≤ R ∧ (i ∈ S →
        ∀ b : I → ℝ, ∀ ε : ℝ, 0 ≤ ε → (∀ j ∈ S, -ε ≤ b j) → b i < 0 →
        ∀ z, A i z = b i → (∀ j ∈ S, A j z ≤ b j) →
        ∃ y, (∀ j ∈ S, A j y ≤ b j) ∧ ‖y‖ ≤ R * ε) := by
      by_cases hi : i ∈ S
      · by_cases nz : ∃ v, A i v = 1
        · obtain ⟨v,one⟩ := nz
          obtain ⟨C,p,h⟩ := ih _ (erase_ssubset hi) (reduce A i v)
          let M := ∑ j ∈ S, |A j v|
          have pos : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
          let D := C * (1+M)
          have dp : 0 ≤ D := mul_nonneg p (by linarith)
          refine ⟨D + (1 + ‖A i‖ * D) * ‖v‖,by positivity,?_⟩
          intro _ b ε pe small neg z eq ok
          have bi : |b i| ≤ ε := by rw [abs_of_neg neg]; linarith [small i hi]
          exact eliminate one h pe small bi eq ok M D pos
            (fun j hj => single_le_sum (f := fun j => |A j v|) (fun _ _ => abs_nonneg _) hj) rfl
        · refine ⟨0, le_rfl, ?_⟩
          intro _ b ε pe small neg z eq _
          exfalso
          apply nz
          refine ⟨(b i)⁻¹ • z,?_⟩
          rw [map_smul,smul_eq_mul,eq,inv_mul_cancel₀ neg.ne]
      · exact ⟨0, le_rfl,fun e => (hi e).elim⟩
    let R (i : I) := (per i).choose
    have p : ∀ i ∈ S, 0 ≤ R i := fun i _ => (per i).choose_spec.1
    refine ⟨∑ i ∈ S, R i,sum_nonneg p,?_⟩
    intro b ε pe small feas
    obtain ⟨z,good⟩ := feas
    by_cases fail : ∃ i ∈ S, b i < 0
    · obtain ⟨i,hi,n,w,eq,ok⟩ := first_hit fail good
      obtain ⟨y,h,r⟩ := (per i).choose_spec.2 hi b ε pe small n w eq ok
      exact ⟨y,h,r.trans (mul_le_mul_of_nonneg_right (single_le_sum p hi) pe)⟩
    · push Not at fail
      exact ⟨0,fun j hj => by simpa using fail j hj,by simpa using mul_nonneg (sum_nonneg p) pe⟩

theorem uniform_distance (h : Uniform A S C) (pe : 0 ≤ ε)
    (x : E) (hx : ∀ j ∈ S, A j x ≤ b j + ε) (feas : ∃ z, ∀ j ∈ S, A j z ≤ b j) :
    ∃ y, (∀ j ∈ S, A j y ≤ b j) ∧ ‖y - x‖ ≤ C * ε := by
  let b' (j : I) := b j - A j x
  obtain ⟨z,hz⟩ := feas
  have fit : ∀ j ∈ S, A j (z - x) ≤ b' j := by
    intro j hj
    rw [map_sub]
    unfold b'
    linarith [hz j hj]
  have a : ∀ j ∈ S, -ε ≤ b' j := by
    intro j hj
    unfold b'
    linarith [hx j hj]
  obtain ⟨w,hw,r⟩ := h b' ε pe a ⟨_,fit⟩
  refine ⟨w + x,?_,by simpa using r⟩
  intro j hj
  rw [map_add]
  exact le_sub_iff_add_le.mp (hw j hj)

end DimerLimit
