module

public import Tetrix.Prefix

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Tetrix


/-- Compactness gives one global coloring from independent finite tests. See `lem:compact`. -/
theorem compactColoring {X : Type} [MetricSpace X] (h : Tests X) :
    ∃ (r : ℕ → ℕ) (c : X → Address), ∀ x y k, Fits r k x y (c x) (c y) := by
  obtain ⟨r, test⟩ := h
  let B := fun t : X × X × ℕ =>
    {c : X → Address | Fits r t.2.2 t.1 t.2.1 (c t.1) (c t.2.1)}
  have cl : ∀ t, IsClosed (B t) := by
    rintro ⟨x, y, k⟩
    let m := max k (r k)
    let proj := fun c : X → Address => (initialWord m (c x), initialWord m (c y))
    have cont : Continuous proj :=
      ((continuous_initialWord m).comp (continuous_apply x)).prodMk
        ((continuous_initialWord m).comp (continuous_apply y))
    refine depends proj cont _ fun c d t => finitePrefix r k x y ?_ ?_
    · exact fun j b => congrFun (congrArg Prod.fst t) ⟨j, b⟩
    · exact fun j b => congrFun (congrArg Prod.snd t) ⟨j, b⟩
  have fin : ∀ S : Finset (X × X × ℕ), (univ ∩ ⋂ t ∈ S, B t).Nonempty := by
    intro S
    obtain ⟨c, ok⟩ := test (S.sup fun t => t.2.2)
      (S.image Prod.fst ∪ S.image fun t => t.2.1)
    refine ⟨c, mem_univ _, mem_iInter₂.mpr fun t b => ok _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ b)) _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ b)) _ (Finset.le_sup (f := fun z => z.2.2) b)⟩
  obtain ⟨c, _, u⟩ := isCompact_univ.inter_iInter_nonempty B cl fin
  rw [mem_iInter] at u
  exact ⟨r, c, fun x y k => u (x, y, k)⟩

variable {X : Type} [MetricSpace X] [CompactSpace X]

theorem inverse_modulus {f : X → Point} (e : Topology.IsEmbedding f)
    {ε : ℝ} (pos : 0 < ε) : ∃ δ > 0, ∀ x y, dist (f x) (f y) < δ → dist x y < ε := by
  let a := e.toHomeomorph
  have : CompactSpace (range f) := isCompact_iff_compactSpace.mp (isCompact_range e.continuous)
  obtain ⟨d, p, h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous a.symm.continuous) ε pos
  refine ⟨d, p, fun x y t => ?_⟩
  have u := h (a := a x) (b := a y) t
  rwa [a.symm_apply_apply, a.symm_apply_apply] at u

/-- The finite tests characterize embeddings of compact metric spaces. See `thm:criterion`. -/
theorem criterion (X : Type) [MetricSpace X] [CompactSpace X] :
    Embeds X ↔ Tests X := by
  constructor
  · rintro ⟨f, e, g⟩
    choose c color using fun x => (coherent (f x)).mp (g x)
    have r : ∀ k, ∃ m, ∀ x y,
        (dist x y < radius m → Near k (c x) (c y)) ∧
        (Near m (c x) (c y) → dist x y ≤ radius k) := by
      intro k
      obtain ⟨a, ap, s⟩ := Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous e.continuous) _ (radius_pos k)
      obtain ⟨b, bp, t⟩ := inverse_modulus e (radius_pos k)
      obtain ⟨m, am, bm⟩ := (show ∃ m, radius m < a ∧ radius m < b/3 by
        obtain ⟨m, w⟩ := small (lt_min ap (by positivity : 0 < b/3))
        exact ⟨m, lt_min_iff.mp w⟩)
      refine ⟨m, fun x y => ⟨fun d => (compare k (color x k) (color y k)).1
        (s (d.trans am)).le, fun v => (t x y ?_).le⟩⟩
      exact ((compare m (color x m) (color y m)).2 v).trans_lt (by linarith)
    choose a ha using r
    exact ⟨a, fun _ _ => ⟨c, fun x _ y _ k _ => ha k x y⟩⟩
  · intro h
    obtain ⟨r, c, t⟩ := compactColoring h
    choose f loc using fun x => (coding (c x)).exists
    have cont : Continuous f := by
      apply UniformContinuous.continuous
      refine Metric.uniformContinuous_iff.mpr fun ε ep => ?_
      obtain ⟨k, sm⟩ := small (by positivity : 0 < ε/3)
      exact ⟨_, radius_pos (r k), fun {x y} d =>
        ((compare k (loc x k) (loc y k)).2 ((t x y k).1 d)).trans_lt (by linarith)⟩
    have inj : Injective f := by
      intro x y eq
      by_contra ne
      obtain ⟨k, lt⟩ := small (dist_pos.mpr ne)
      exact lt.not_ge ((t x y k).2
        ((compare (r k) (loc x _) (loc y _)).1 (by rw [eq, dist_self]; exact (radius_pos _).le)))
    exact ⟨f, (cont.isClosedEmbedding inj).isEmbedding, fun x => (coherent _).mpr ⟨c x, loc x⟩⟩

end Tetrix
