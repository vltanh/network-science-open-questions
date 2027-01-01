module

public import CliqueSubdivisions.ArmsRun

@[expose] public section

namespace CliqueSubdivisions.Arms

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {Ω I V α : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [DecidableEq α]
  [Fintype α]
variable {H : Finset Ω} {R U : Finset I} {M : Ω → I → I}
variable {f : I → V} {root : α → I} {L : V → Option α} {F : α → Finset I}
variable {D B A k t : ℕ} {q : ℝ}

def plan (α : Type) [Fintype α] (n : ℕ) := univ.toList.flatMap (List.replicate n (α := α))

omit [DecidableEq α] in
lemma plan_length (α : Type) [Fintype α] (n : ℕ) :
    (plan α n).length = Fintype.card α * n := by
  have h (l : List α) : (l.flatMap (List.replicate n)).length = l.length * n := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih,add_mul,add_comm]
  rw [plan,h,length_toList,card_univ]

lemma plan_count (a : α) (n : ℕ) : (plan α n).count a = n := by
  have h (l : List α) : (l.flatMap (List.replicate n)).count a = l.count a * n := by
    induction l with
    | nil => simp
    | cons b l ih =>
      by_cases he : b = a
      · simp [he,ih,add_mul,add_comm]
      simp [List.count_replicate,he,ih,List.count_cons_of_ne he]
  rw [plan,h,List.count_eq_one_of_mem (nodup_toList _) (mem_toList.mpr (mem_univ _)),one_mul]

private lemma miss_upper (hk : 0 < k) (hb : 0 < B) (hb' : B ≤ 384*k^7) :
    (B:ℝ) / (B+(k^4:ℕ)*(k:ℝ)^4) ≤ 384 / k := by
  have h : (B:ℝ) ≤ 384*k^7 := by exact_mod_cast hb'
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k),Nat.cast_nonneg (α := ℝ) B]

lemma finish (hk : 0 < k) (hb : 0 < B) (hb' : B ≤ 384*k^7)
    (hA : Fintype.card α = A) :
    Finish D A B f root M (fun ω => ¬ Routed f root (M ω))
      t (2*k^4) (A*A*(384/(k:ℝ))) := by
  intro H R U L F h hS hsize
  let E (p : α × α) (ω : Ω) := p.1 ≠ p.2 ∧ Miss M (F p.1) (F p.2) ω
  have hr : R.card ≤ B := by have := hS.remaining; omega
  have hmiss (p : α × α) : mass H (E p) ≤ H.card * (384/(k:ℝ)) := by
    by_cases he : p.1 = p.2
    · rw [mass_zero (fun ω _ h => h.1 he)]
      positivity
    have hmin : (k:ℝ)^4 ≤ (F p.2).card := by
      exact_mod_cast (show k^4 ≤ (F p.2).card by have := hsize p.2; omega)
    have hg := gap (k^4) (show 0 < (B:ℝ) from Nat.cast_pos.mpr hb) (by positivity : 0 ≤ (k:ℝ)^4)
      h.law (Nat.cast_le.mpr hr) (h.live p.1) (h.live p.2)
      (h.distinct _ _ he) (hsize p.1) hmin
    exact (mass_mono (fun _ _ h => h.2)).trans
      (hg.trans (mul_le_mul_of_nonneg_left (miss_upper hk hb hb') (by positivity)))
  refine (mass_mono ?_).trans ((mass_union H E).trans ((sum_le_sum (fun p _ => hmiss p)).trans_eq ?_))
  · intro ω hω hn
    by_contra h'
    apply hn
    refine ⟨L,h.clear,?_⟩
    intro a b hab
    by_contra hnone
    apply h'
    refine ⟨(a,b),hab,?_⟩
    intro i hi hej
    exact hnone ⟨i,h.reached ω hω _ _ hi,h.reached ω hω _ _ hej⟩
  rw [sum_const,card_univ,Fintype.card_prod,hA,nsmul_eq_mul]
  push_cast
  ring

def work (A k : ℕ) := A*(4*k^2)+A*(2*k^4)

def overhead (A k : ℕ) (q : ℝ) :=
  price 0 (A*(4*k^2)) 1 q (price 0 (A*(2*k^4)) (k^2) q
    (A*A*(384/(k:ℝ))))

lemma schedule (hk : 0 < k) (hb : 0 < B) (hb' : B ≤ 384*k^7)
    (hA : Fintype.card α = A) (hbudget : Budget D A B (work A k) q)
    (h : Ready D f root M H R U L F) (hS : Stage D A B 0 R U)
    (hF : ∀ a, 1 ≤ (F a).card) :
    mass H (fun ω => ¬ Routed f root (M ω)) ≤ H.card * overhead A k q := by
  have hq := hbudget.nonneg
  have h₁ : (plan α (4*k^2)).length = A*(4*k^2) := by rw [plan_length,hA]
  have h₂ : (plan α (2*k^4)).length = A*(2*k^4) := by rw [plan_length,hA]
  unfold overhead
  rw [← h₁,← h₂]
  apply run (r := 4*k^2) hbudget (by norm_num) (by unfold price; positivity) _ h hS
  · rw [h₁,work]; omega
  · intro a; have := hF a; omega
  · intro a; rw [plan_count]; omega
  intro H' R' U' L' F' h' hs' hf'
  apply run (r := 2*k^4) hbudget (by positivity) (by positivity) _ h' hs'
  · rw [h₁,h₂,work]; omega
  · intro a; have := hf' a; omega
  · intro a; rw [plan_count]; have := hf' a; omega
  exact finish hk hb hb' hA

end

end CliqueSubdivisions.Arms
