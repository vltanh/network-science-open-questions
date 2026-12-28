module

public import PortCurve.Change

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace PortCurve


variable {X : Type} [MetricSpace X]

theorem Agree.outside {s t K : Set X} (a : Agree s t K) (c : IsClosed K) {x : X}
    (u : x ∉ K) (v : x ∈ frontier t) : x ∈ frontier s := by
  refine ⟨?_, fun m => v.2 (mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (Filter.inter_mem (mem_interior_iff_mem_nhds.mp m)
      (c.isOpen_compl.mem_nhds u)) fun y hy => (a y hy.2).mp hy.1))⟩
  apply mem_closure_iff_nhds.mpr
  intro V h
  obtain ⟨y, ⟨yv, yn⟩, yt⟩ := mem_closure_iff_nhds.mp v.1 (V ∩ Kᶜ)
    (Filter.inter_mem h (c.isOpen_compl.mem_nhds u))
  exact ⟨y, yv, (a y yn).mpr yt⟩

structure Region (O : Set X) where
  side : Set X
  box : Set X
  closed : IsClosed box
  inside : box ⊆ O
  unique : (frontier side ∩ O).Subsingleton
  deep : frontier side ∩ O ⊆ interior box

def Shrink {O : Set X} (n : ℕ) (a b : Region O) : Prop :=
  b.box ⊆ interior a.box ∧ Agree a.side b.side b.box ∧ (frontier b.box).encard ≤ 2 ∧
  ∀ x ∈ b.box, ∀ y ∈ b.box, dist x y < 1 / ((n : ℝ) + 1)

theorem shrink {O : Set X} (h : ∀ p : X, Bound p 3) (n : ℕ) (a : Region O) :
    ∃ b, Shrink n a b := by
  by_cases t : (frontier a.side ∩ O).Nonempty
  · obtain ⟨p, hp⟩ := t
    let r : ℝ := 1 / ((n : ℝ) + 1)
    have pos : 0 < r := by unfold r; positivity
    let U := interior a.box ∩ Metric.ball p (r / 2)
    have u : U ∈ 𝓝 p := Filter.inter_mem (isOpen_interior.mem_nhds (a.deep hp))
        (Metric.ball_mem_nhds p (by positivity))
    have sep : frontier a.side ∩ O ⊆ {p} := fun _ m => a.unique m hp
    obtain ⟨I, s, c, i, b, e, sub, loc⟩ := change p a.side O U (h p) sep u
      (inter_subset_left.trans (interior_subset.trans a.inside))
    refine ⟨⟨s, I, c, i.trans (inter_subset_left.trans (interior_subset.trans a.inside)),
      sub, loc⟩, i.trans inter_subset_left, e, b, ?_⟩
    intro x hx y hy
    have k : dist x p < r / 2 := (i hx).2
    have l : dist y p < r / 2 := (i hy).2
    change dist x y < r
    linarith [dist_triangle_right x y p]
  · have nil : frontier a.side ∩ O = ∅ := not_nonempty_iff_eq_empty.mp t
    exact ⟨⟨a.side, ∅, isClosed_empty, empty_subset _, a.unique, by rw [nil]; exact empty_subset _⟩,
      empty_subset _, fun _ _ => Iff.rfl, by simp, fun _ hx => False.elim hx⟩

theorem nested_limit {O : Set X} (r : ℕ → Region O)
    (step : ∀ n, Shrink n (r n) (r (n+1))) :
    ∃ t : Set X, Agree (r 0).side t (r 0).box ∧ (frontier t ∩ O).Subsingleton ∧
      ∀ x ∈ frontier t ∩ O, Bound x 2 := by
  have nested : Antitone fun n => (r n).box :=
    antitone_nat_of_succ_le fun n => (step n).1.trans interior_subset
  have stable : ∀ n m, n ≤ m → Agree (r n).side (r m).side (r n).box := by
    intro n m l
    induction m, l using Nat.le_induction with
    | base => exact fun _ _ => Iff.rfl
    | succ m l ih =>
      intro x hx
      exact (ih x hx).trans ((step m).2.1 x fun b => hx (nested (Nat.le_succ_of_le l) b))
  let t := {x | ∃ n, x ∉ (r n).box ∧ x ∈ (r n).side}
  have all : ∀ n, Agree (r n).side t (r n).box := by
    intro n x hx
    refine ⟨fun m => ⟨n, hx, m⟩, ?_⟩
    rintro ⟨m, b, s⟩
    exact (stable n (max n m) (le_max_left _ _) x hx).mpr
      ((stable m (max n m) (le_max_right _ _) x b).mp s)
  have hit : ∀ x ∈ frontier t ∩ O, ∀ n, x ∈ (r n).box := by
    intro x hx n
    by_contra e
    exact e (interior_subset ((r n).deep
      ⟨(all n).outside (r n).closed e hx.1, hx.2⟩))
  refine ⟨t, all 0, ?_, ?_⟩
  · intro x hx y hy
    by_contra ne
    obtain ⟨n, d⟩ := exists_nat_one_div_lt (dist_pos.mpr ne)
    exact d.not_ge ((step n).2.2.2 x (hit x hx _) y (hit y hy _)).le
  · intro x hx U u
    obtain ⟨ε, ep, su⟩ := Metric.mem_nhds_iff.mp u
    obtain ⟨n, d⟩ := exists_nat_one_div_lt ep
    refine ⟨(r (n+1)).box, mem_interior_iff_mem_nhds.mp
        ((step (n+1)).1 (hit x hx _)), ?_, ?_⟩
    · exact fun y hy => su (((step n).2.2.2 y hy x (hit x hx _)).trans d)
    · simpa using (step n).2.2.1

/-- A single frontier point can be replaced by at most one point of order at most two. See `lem:move`. -/
theorem move {X : Type} [MetricSpace X] (h : ∀ p : X, Bound p 3) (p : X) (s O : Set X)
    (op : IsOpen O) (sep : frontier s ∩ O ⊆ {p}) :
    ∃ t K : Set X, IsClosed K ∧ K ⊆ O ∧ Agree s t K ∧ (frontier t ∩ O).Subsingleton ∧
      ∀ x ∈ frontier t ∩ O, Bound x 2 := by
  by_cases t : (frontier s ∩ O).Nonempty
  · obtain ⟨x, hx⟩ := t
    obtain ⟨K, kp, c, i⟩ := exists_mem_nhds_isClosed_subset (op.mem_nhds hx.2)
    have one : (frontier s ∩ O).Subsingleton := subsingleton_singleton.anti sep
    let a : Region O := ⟨s, K, c, i, one, fun _ u =>
      (one u hx).symm ▸ mem_interior_iff_mem_nhds.mpr kp⟩
    choose next hnext using fun n (b : Region O) => shrink h n b
    let r : ℕ → Region O := Nat.rec a next
    obtain ⟨v, e, j, k⟩ := nested_limit r (fun n => hnext n (r n))
    exact ⟨v, K, c, i, e, j, k⟩
  · exact ⟨s, ∅, isClosed_empty, empty_subset _, fun _ _ => Iff.rfl,
      subsingleton_singleton.anti sep, fun x hx => (t ⟨x, hx⟩).elim⟩

end PortCurve
