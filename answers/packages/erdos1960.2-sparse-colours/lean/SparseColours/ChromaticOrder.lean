module

public import SparseColours.OddLimit

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {q n j : ℕ} {c : ℝ} {m : ℕ → ℕ}

open Filter Topology

lemma admits_succ (ω : Fresh (Fin n) j) (h : admits ω q) : admits ω (q+1) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨fun v => (f v).castSucc,fun i => Fin.castSucc_injective _ |>.ne (hf i)⟩

lemma as_colour [NeZero q] (ω : Fresh (Fin n) j) :
    feasible q 0 (lastGraph 0 ω.val) = if admits ω q then 1 else 0 := by
  have h : opt q (lastGraph 0 ω.val) ≤ 0 ↔ admits ω q := by
    rw [feasible_iff]
    unfold admits proper
    simp only [last_list,add_zero,Multiset.mem_coe,List.mem_ofFn]
    constructor
    · rintro ⟨f,h⟩
      exact ⟨f,fun i => h _ ⟨i,rfl⟩⟩
    · rintro ⟨f,h⟩
      exact ⟨f,fun _ ⟨i,hi⟩ => hi ▸ h i⟩
  simp only [feasible,h]

lemma palette_diff [NeZero q] (hj : j ≤ n.choose 2) :
    chromaticProb n j (q+1) =
      failureProb (Fin n) q 0 j - failureProb (Fin n) (q+1) 0 j := by
  have ht : j ≤ lengthAll (Fin n) := by simpa [lengthAll]
  have aux (V : Type) [Fintype V] : survivesAt V (q+1) 0 j - survivesAt V q 0 j =
      avg (fun ω : Fresh V j => feasible (q+1) 0 (lastGraph 0 ω.val) - feasible q 0 (lastGraph 0 ω.val)) :=
    (avg_sub _ _).symm
  rw [failure_formula _ _ ht,failure_formula _ _ ht,sub_sub_sub_cancel_left, aux, chromaticProb]
  congr 1
  · exact Subsingleton.elim _ _
  funext ω
  rw [as_colour,as_colour,Nat.add_sub_cancel]
  have hh := admits_succ (q:=q) ω
  split_ifs <;> norm_num
  all_goals tauto

lemma chromatic_eq [NeZero q] [NeZero (q-1)] (hq : 3 ≤ q) (hj : j ≤ n.choose 2) :
    chromaticProb n j q =
      failureProb (Fin n) (q-1) 0 j - failureProb (Fin n) q 0 j := by
  simpa only [Nat.sub_add_cancel (show 1 ≤ q by omega)] using palette_diff (q:=q-1) hj

lemma empty_density :
    Tendsto (fun n : ℕ => ((0:ℕ):ℝ) / n) atTop (𝓝 0) := by
  simp

lemma left_colours [NeZero (q-1)] (hq : 3 ≤ q)
    (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 c))
    (hl : lowerBoundary q < c) :
    Tendsto (fun n => failureProb (Fin n) (q-1) 0 (m n)) atTop (𝓝 1) := by
  rcases hq.eq_or_lt with he|he
  · subst q
    exact odd_obstruction (by simpa [lowerBoundary] using hl) hm
  have h : threshold (q-1) 0 < c := by simpa only [lowerBoundary,dite_eq_left he] using hl
  exact (failure_sides (q-1) (by omega) le_rfl hm (r:=fun _ => 0) empty_density).2 h

lemma left_strict [NeZero q] (hq : 3 ≤ q) : lowerBoundary q < threshold q 0 := by
  rcases hq.eq_or_lt with he|he
  · subst q
    simpa only [lowerBoundary,lt_self_iff_false,dite_eq_right,not_false_eq_true] using initial_gap hq
  rw [lowerBoundary,dite_eq_left he]
  have : NeZero (q-1) := ⟨by omega⟩
  simpa only [Nat.sub_add_cancel (show 1 ≤ q by omega)] using palette_separation.1 (q-1) (by omega)

lemma right_colours [NeZero q] (hq : 3 ≤ q)
    (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 (threshold q 0))) :
    Tendsto (fun n => failureProb (Fin n) (q+1) 0 (m n)) atTop (𝓝 0) :=
  (failure_sides (q+1) (by omega) le_rfl hm (r:=fun _ => 0) empty_density).1
    (palette_separation.1 q hq)

theorem typical (q : ℕ) [NeZero q] (hq : 3 ≤ q) {m : ℕ → ℕ} {c : ℝ}
    (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 c))
    (hl : lowerBoundary q < c) (hu : c < threshold q 0) :
    Tendsto (fun n => chromaticProb n (m n) q) atTop (𝓝 1) := by
  have : NeZero (q-1) := ⟨by omega⟩
  have h₁ := left_colours hq hm hl
  have h₂ := (failure_sides q hq le_rfl hm (r:=fun _ => 0) empty_density).1 hu
  have h := h₁.sub h₂
  rw [sub_zero] at h
  exact h.congr' ((eventual_capacity hm).mono fun _ hn => (chromatic_eq hq hn).symm)

end SparseColours.Occ
