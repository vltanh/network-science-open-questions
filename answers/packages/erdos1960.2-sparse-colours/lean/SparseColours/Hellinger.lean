module

public import SparseColours.Sensitivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V] {m n Γ : ℕ}
variable {D F : Graph V → ℝ}
open Real (sqrt exp)
variable {A : Type} [Fintype A]

open Filter Topology

def massOf {I : Type} [Fintype I] (X : I → A) (a : A) :=
  avg fun i => if X i = a then (1:ℝ) else 0

omit [Fintype A] in
lemma massOf_nn {I : Type} [Fintype I] (X : I → A) (a : A) : 0 ≤ massOf X a :=
  avg_nonneg (fun i => by split <;> simp)

lemma pushed_mean {I : Type} [Fintype I] (X : I → A) (s : A → ℝ) :
    avg (fun i => s (X i)) = ∑ a : A, massOf X a * s a := by
  simp only [massOf,← avg_mul,← avg_sum,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

def tiltRoot (a b : ℝ) := (sqrt a - sqrt b)/(sqrt a + sqrt b)

lemma root_identity {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a-b) * tiltRoot a b = (sqrt a - sqrt b)^2 ∧
    (a+b) * (tiltRoot a b)^2 ≤ (sqrt a - sqrt b)^2 := by
  by_cases h : 0 < sqrt a + sqrt b
  · have he : a-b = (sqrt a - sqrt b) * (sqrt a + sqrt b) := by
      rw [mul_comm,← sq_sub_sq,Real.sq_sqrt ha,Real.sq_sqrt hb]
    have hh : a+b ≤ (sqrt a + sqrt b)^2 := by
      rw [add_sq,Real.sq_sqrt ha,Real.sq_sqrt hb]
      linarith only [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
    unfold tiltRoot
    constructor
    · rw [he]; field_simp
    · exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq (by field_simp)
  have h₁ : sqrt a = 0 := by linarith [Real.sqrt_nonneg a,Real.sqrt_nonneg b]
  have h₂ : sqrt b = 0 := by linarith [Real.sqrt_nonneg a,Real.sqrt_nonneg b]
  simp only [tiltRoot,h₁,h₂,sub_self,add_zero,div_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero,le_refl,and_self]

lemma root_distance {I J : Type} [Fintype I] [Fintype J] {C : ℝ} (hC : 0 < C)
    (X : I → A) (Y : J → A)
    (h : ∀ s : A → ℝ, n * (avg (fun i => s (X i)) - avg (fun j => s (Y j)))^2 ≤
      C * (variance (fun i => s (X i)) + variance (fun j => s (Y j)))) :
    n * ∑ a : A, (sqrt (massOf X a) - sqrt (massOf Y a))^2 ≤ C := by
  let s := fun a => tiltRoot (massOf X a) (massOf Y a)
  let D := ∑ a : A, (sqrt (massOf X a) - sqrt (massOf Y a))^2
  have hh (a : A) := root_identity (massOf_nn X a) (massOf_nn Y a)
  have hm : avg (fun i => s (X i)) - avg (fun j => s (Y j)) = D := by
    rw [pushed_mean,pushed_mean,← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by rw [← sub_mul]; exact (hh a).1
  have hv : avg (fun i => s (X i)^2) + avg (fun j => s (Y j)^2) ≤ D := by
    rw [pushed_mean X (fun a => s a^2),pushed_mean Y (fun a => s a^2),← sum_add_distrib]
    exact sum_le_sum fun a _ => by rw [← add_mul]; exact (hh a).2
  specialize h s
  rw [hm,variance,variance] at h
  rcases (show 0 ≤ D from sum_nonneg fun _ _ => sq_nonneg _).eq_or_lt with he|he
  · change _ * D ≤ _
    rw [← he,mul_zero]; exact hC.le
  apply le_of_mul_le_mul_right _ he
  rw [mul_assoc,← sq]
  exact h.trans (mul_le_mul_of_nonneg_left ((add_le_add (sub_le_self _ (sq_nonneg _))
    (sub_le_self _ (sq_nonneg _))).trans hv) hC.le)

theorem hellinger (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m < Γ*n →
      ∀ {A : Type} [Fintype A] (F : Multiset (Pair (Fin n)) → A), ignoresLeaves F →
      n * ∑ a : A, (Real.sqrt (statLaw m F a) - Real.sqrt (statLaw (m+1) F a))^2 ≤ C := by
  obtain ⟨C,hC,h⟩ := sensitivity Γ
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn
  intro m hm B _ G hg
  have h₀ := root_distance (n:=n) hC (fun ω : Fresh (Fin n) m => G (edgeBag ω))
    (fun ω : Fresh (Fin n) (m+1) => G (edgeBag ω)) (fun s =>
      hn m hm (fun x => s (G x)) (fun x e he => congrArg s (hg x e he)))
  unfold statLaw
  unfold massOf at h₀
  convert! h₀ using 1
  congr!

end SparseColours.Occ
