module

public import LastCycles.PoissonMoments
public import LastCycles.Orbit

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}
variable {L : List ℕ} {S : ℝ} {p : Fin l ↪ V}
open Filter Topology

variable {a : Fin r ↪ ℕ} {z : Fin r → ℕ} {m k j : ℕ} {T : Finset (Fin r)}

lemma factorial_zero (he : cycles l G = m) (h : m < L.count l) :
    factorialProduct G L = 0 := by
  induction L with
  | nil => simp at h
  | cons u L ih =>
    rw [factorialProduct]
    by_cases h₁ : m < L.count l
    · rw [ih h₁,mul_zero]
    have hh : u = l := by
      by_contra h'
      rw [List.count_cons_of_ne h'] at h
      exact h₁ h
    subst u
    rw [List.count_cons_self] at h
    have hx : m = L.count l := by omega
    rw [he,hx,sub_self,zero_mul]

lemma factorial_nonneg (hg : Simple G) (hl : validList L) :
    0 ≤ factorialProduct G L := by
  induction L with
  | nil => simp [factorialProduct]
  | cons l L ih =>
    obtain ⟨hl,hL⟩ := valid_cons.mp hl
    obtain ⟨m,hm⟩ := cycles_natural hg hl
    rw [factorialProduct]
    rcases le_or_gt (L.count l) m with h|h
    · exact mul_nonneg (sub_nonneg.mpr (by rw [hm]; exact_mod_cast h)) (ih hL)
    rw [factorial_zero hm h,mul_zero]

lemma falling_times (he : cycles l G = m) (h : l ∉ L) (j : ℕ) :
    factorialProduct G (List.replicate j l ++ L) =
      m.descFactorial j * factorialProduct G L := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,factorialProduct,List.count_append,
      List.count_eq_zero_of_not_mem h,List.count_replicate,
      ite_eq_left (by simp),add_zero,ih,he,Nat.descFactorial_succ,Nat.cast_mul]
    rcases le_or_gt j m with hj|hj
    · rw [Nat.cast_sub hj,mul_assoc]
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr hj]

def partialEvent (T : Finset (Fin r)) (a : Fin r ↪ ℕ) (z : Fin r → ℕ) (G : Graph V) : Prop :=
  ∀ i ∈ T, cycles (a i) G = z i

def slice (T : Finset (Fin r)) (a : Fin r ↪ ℕ) (z : Fin r → ℕ)
    (L : List ℕ) (G : Graph V) :=
  indicator (partialEvent T a z) G * factorialProduct G L

lemma slice_nonneg (T : Finset (Fin r)) (a : Fin r ↪ ℕ) (z : Fin r → ℕ)
    (hg : Simple G) (hl : validList L) : 0 ≤ slice T a z L G :=
  mul_nonneg (by unfold indicator; split <;> simp) (factorial_nonneg hg hl)

lemma slice_insert (T : Finset (Fin r)) (a : Fin r ↪ ℕ) (z : Fin r → ℕ)
    (L : List ℕ) (u : Fin r) (he : cycles (a u) G = m) :
    slice (insert u T) a z L G =
      (if m = z u then 1 else 0) * slice T a z L G := by
  have hh : partialEvent (insert u T) a z G ↔ m = z u ∧ partialEvent T a z G := by
    simp only [partialEvent,forall_mem_insert,he,Nat.cast_inj]
  unfold slice indicator
  by_cases h : m = z u <;> by_cases h' : partialEvent T a z G
  · rw [ite_eq_left (hh.mpr ⟨h,h'⟩),ite_eq_left h,ite_eq_left h',one_mul,one_mul]
  · rw [ite_eq_right (fun t => h' (hh.mp t).2),ite_eq_right h',zero_mul,mul_zero]
  all_goals rw [ite_eq_right (fun t => h (hh.mp t).1),ite_eq_right h,zero_mul,zero_mul]


lemma slice_replicate (T : Finset (Fin r)) (a : Fin r ↪ ℕ) (z : Fin r → ℕ)
    (L : List ℕ) (u : Fin r) (he : cycles (a u) G = m) (h : a u ∉ L) (j : ℕ) :
    slice T a z (List.replicate j (a u) ++ L) G =
      m.descFactorial j * slice T a z L G := by
  rw [slice,slice,falling_times he h]
  ring

end LastCycles
