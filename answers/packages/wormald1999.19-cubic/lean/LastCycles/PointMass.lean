module

public import LastCycles.Sieve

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

variable {u : Fin r}

def poissonAt (d : ℕ) (a : Fin r ↪ ℕ) (z : Fin r → ℕ) (i : Fin r) :=
  exp (-intensity d (a i)) * intensity d (a i)^(z i)/(z i).factorial

lemma slice_empty (d n : ℕ) (a : Fin r ↪ ℕ) (z : Fin r → ℕ) (L : List ℕ) :
    sliceAvg d n ∅ a z L = mixed d n L := by
  have h : ∀ G : Graph (Fin n), partialEvent ∅ a z G := by simp [partialEvent]
  unfold sliceAvg mixed
  congr 1
  funext G
  rw [slice,indicator,ite_eq_left (h G),one_mul]

lemma slice_full (d n : ℕ) (a : Fin r ↪ ℕ) (z : Fin r → ℕ) :
    sliceAvg d n univ a z [] = countMass d n a z := by
  have h : partialEvent univ a z (V:=Fin n) = countEvent a z := by
    ext; simp [partialEvent,countEvent]
  unfold sliceAvg countMass
  congr 1
  funext G
  rw [slice,h,factorialProduct,mul_one]

lemma reps_valid (z : Fin r → ℕ) (hu : 3 ≤ a u) (hL : validList L) (j : ℕ) :
    validList (reps a z u L j) := by
  intro l hl
  rcases List.mem_append.mp hl with h|h
  · rw [(List.mem_replicate.mp h).2]; exact hu
  exact hL l h

lemma reps_avoid (z : Fin r → ℕ) (hu : u ∉ T)
    (h : ∀ i ∈ insert u T, a i ∉ L) (j : ℕ) :
    ∀ i ∈ T, a i ∉ reps a z u L j := by
  intro i hi he
  rcases List.mem_append.mp he with h'|h'
  · have hh := a.injective (List.mem_replicate.mp h').2
    exact hu (hh ▸ hi)
  exact h i (mem_insert_of_mem hi) h'

lemma slice_limit (hd : 2 ≤ d) (ha : ∀ i, 3 ≤ a i) (z : Fin r → ℕ)
    (hL : validList L) (h : ∀ i ∈ T, a i ∉ L) :
    Tendsto (fun n => sliceAvg d n T a z L) atTop
      (𝓝 ((∏ i ∈ T, poissonAt d a z i) * (L.map (intensity d)).prod)) := by
  induction T using Finset.induction_on generalizing L with
  | empty =>
    simp only [slice_empty,prod_empty,one_mul]
    exact mixed_limit hd hL
  | @insert u T hu ih =>
    rw [prod_insert hu,mul_assoc]
    refine poisson_sieve (g:=fun j n => sliceAvg d n T a z (reps a z u L j))
      (k:=z u) (x:=intensity d (a u)) ?_
      (fun n j => sieve_avg d n T z hL (ha u) (h u (mem_insert_self _ _)) j)
    intro j
    have hh := ih (reps_valid z (ha u) hL j) (reps_avoid z hu h j)
    simp only [reps,List.map_append,List.map_replicate,List.prod_append,
      List.prod_replicate] at hh
    rw [mul_left_comm]
    exact hh

lemma count_limit (hd : 2 ≤ d) (ha : ∀ i, 3 ≤ a i) (z : Fin r → ℕ) :
    Tendsto (fun n => countMass d n a z) atTop (𝓝 (independent (intensity d) a z)) := by
  have h := slice_limit (T:=univ) (L:=[]) hd ha z (by simp [validList]) (by simp)
  simp only [slice_full,List.map_nil,List.prod_nil,mul_one] at h
  exact h

end LastCycles
