module

public import CliqueSubdivisions.J1Mesh
public import CliqueSubdivisions.ExpClockDefs

@[expose] public section

namespace CliqueSubdivisions.Arrival.Exponential

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {r : ℕ} {T : ℝ} {ω : Ω} {D : Fin r → ℕ}

theorem regular_count {r : ℕ} {T : ℝ} {ω : Ω} {D : Fin r → ℕ}
    (h : Regular T ω) (hd : ∀ i, 4 ≤ D i) :
    RegularCount (fun t i => count (D i) t ω) := by
  refine ⟨fun _ _ h' i => (h.paths _ (hd i)).mono h',?_⟩
  intro t
  have he : ∀ᶠ u in 𝓝[≥] t, ∀ i, count (D i) u ω = count (D i) t ω := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨s,hs,he⟩ := (h.paths _ (hd i)).right t
    exact mem_of_superset (Ico_mem_nhdsGE hs) fun u hu => he u hu
  obtain ⟨s,hs,he'⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp he
  exact ⟨s,hs,fun _ hu => funext (he' hu)⟩

private lemma left_counts (h : Regular T ω) (hd : ∀ i, 4 ≤ D i) (t : ℝ) :
    ∃ s < t, ∀ u ∈ Set.Ico s t, ∀ i,
      count (D i) u ω + (if JumpAt (D i) t ω then 1 else 0) = count (D i) t ω := by
  have he : ∀ᶠ u in 𝓝[<] t, ∀ i,
      count (D i) u ω + (if JumpAt (D i) t ω then 1 else 0) = count (D i) t ω := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨s,hs,he⟩ := (h.paths _ (hd i)).left t
    exact mem_of_superset (Ico_mem_nhdsLT hs) fun u hu => he u hu
  obtain ⟨s,hs,he'⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp he
  exact ⟨s,hs,fun _ hu => he' hu⟩

private lemma single_jump (h : Regular T ω) (hD : StrictMono D) (hd : ∀ i, 4 ≤ D i) (t : ℝ) :
    (∑ i, if JumpAt (D i) t ω then 1 else 0 : ℕ) ≤ 1 := by
  by_cases he : ∃ i, JumpAt (D i) t ω
  · obtain ⟨j,hj⟩ := he
    rw [sum_eq_single j]
    · exact (ite_eq_left hj).le
    · intro i _ hi
      exact ite_eq_right (h.separate _ _ (hd j) (hd i) (hD.injective.ne hi.symm) t hj)
    · simp
  push Not at he
  simp [he]

private lemma one_nearby (h : Regular T ω) (hD : StrictMono D) (hd : ∀ i, 4 ≤ D i) (t : ℝ) :
    ∃ a b : ℝ, a < t ∧ t < b ∧
      ∀ u ∈ Set.Ioo a b, ∀ v ∈ Set.Ioo a b,
        (∑ i, count (D i) v ω) ≤ (∑ i, count (D i) u ω) + 1 := by
  obtain ⟨a,ha,hl⟩ := left_counts h hd t
  obtain ⟨b,hb,hr⟩ := (regular_count h hd).2 t
  refine ⟨a,b,ha,hb,?_⟩
  intro u hu v hv
  have hm := (regular_count h hd).1
  have h₁ : (∑ i, count (D i) v ω) ≤ ∑ i, count (D i) t ω := by
    rcases le_total v t with he|he
    · exact sum_le_sum fun i _ => hm he i
    exact le_of_eq (sum_congr rfl fun i _ => congrFun (hr v ⟨he,hv.2⟩) i)
  apply h₁.trans
  rcases lt_or_ge u t with he|he
  · have hh := sum_congr (s₁ := univ) rfl fun i _ => hl u ⟨hu.1.le,he⟩ i
    rw [sum_add_distrib] at hh
    rw [← hh]
    exact Nat.add_le_add_left (single_jump h hD hd t) _
  exact le_trans (sum_le_sum fun i _ => hm he i) (Nat.le_succ _)

/-- A single mesh width controls all cells on the compact time interval. -/
private lemma one_per_cell (hT : 0 < T) (h : Regular T ω) (hD : StrictMono D)
    (hd : ∀ i, 4 ≤ D i) :
    ∀ᶠ k : ℕ in atTop, ∀ i : Fin k,
      (∑ a, count (D a) (mesh T k i.succ) ω) ≤
        (∑ a, count (D a) (mesh T k i.castSucc) ω) + 1 := by
  choose l u hl hu he using one_nearby h hD hd
  have hc : Set.Icc 0 T ⊆ ⋃ t, Set.Ioo (l t) (u t) :=
    fun t _ => Set.mem_iUnion.mpr ⟨t,hl t,hu t⟩
  obtain ⟨δ,hδ,hb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun _ => isOpen_Ioo) hc
  filter_upwards [(mesh_small T).eventually_lt_const hδ] with k hk
  intro i
  have ha : mesh T k i.castSucc ∈ Set.Icc 0 T :=
    ⟨(mesh_pos hT k _).le, ((mesh_strict hT k).monotone (Fin.le_last _)).trans_eq
      (mesh_last T k)⟩
  obtain ⟨t,ht⟩ := hb _ ha
  refine he t _ (ht (Metric.mem_ball_self hδ)) _ (ht ?_)
  rw [Metric.mem_ball,Real.dist_eq,mesh_delta,abs_of_pos (by positivity : 0 < T/((k:ℝ)+1))]
  exact hk

/-- Regular clocks satisfy the matching test on every sufficiently fine mesh. -/
theorem eventually_fine {r : ℕ} {T : ℝ} {ω : Ω} {D : Fin r → ℕ}
    (hT : 0 < T) (h : Regular T ω) (hD : StrictMono D) (hd : ∀ i, 4 ≤ D i) :
    ∀ᶠ k : ℕ in atTop, Fine T k (fun i a => count (D a) (mesh T k i) ω) := by
  obtain ⟨s,hs,he⟩ := (regular_count h hd).2 0
  obtain ⟨a,ha,hl⟩ := left_counts h hd T
  filter_upwards [eventually_gt_atTop 0, (mesh_small T).eventually_lt_const hs,
    (mesh_small T).eventually_lt_const (sub_pos.mpr ha), one_per_cell hT h hD hd]
    with k hk h₁ h₂ hj
  refine ⟨?_,?_,hj⟩
  · have hz := he (mesh T k 0)
      ⟨(mesh_pos hT k _).le,(mesh_zero T k).trans_lt h₁⟩
    exact hz.trans (funext fun i => (h.paths _ (hd i)).origin.1)
  let i : Fin k := ⟨k-1,by omega⟩
  have hi : i.succ = Fin.last k := by
    apply Fin.ext
    simp only [Fin.val_succ,Fin.val_last,i]
    omega
  have hp := mesh_delta T k i
  have hm := mesh_strict hT k (Fin.castSucc_lt_succ (i:=i))
  rw [hi,mesh_last] at hp hm
  have hv : a ≤ mesh T k i.castSucc := by linarith only [hp,h₂]
  refine ⟨i.castSucc,hm,?_⟩
  funext j
  simpa only [mesh_last,ite_eq_right (h.endpoint _ (hd j)),Nat.add_zero] using
    hl _ ⟨hv,hm⟩ j

end

end CliqueSubdivisions.Arrival.Exponential
