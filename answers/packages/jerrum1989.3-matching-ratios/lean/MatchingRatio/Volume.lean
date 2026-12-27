module

public import MatchingRatio.Double

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] [Fintype V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

/-- The height at the endpoint of e in H, for crossing edges. -/
noncomputable def edgeLevel (G : Edges V) (b : Finset V → ℝ) (H e : Finset V) :=
  ∑ x ∈ e ∩ H, height G b x

noncomputable def volume (G : Edges V) (b : Finset V → ℝ) (H : Finset V) (t : ℝ) :=
  ∑ e ∈ G with edgeLevel G b H e = t, b e

theorem Model.vol_nn (h : Model G b K) (H : Finset V) (t : ℝ) : 0 ≤ volume G b H t :=
  sum_nonneg fun _ he => h.edge_nn _ (mem_filter.mp he).1

theorem Split.level (s : Split G H) (xh : x ∈ H) (xy : ({x,y} : Finset V) ∈ G)
    (b : Finset V → ℝ) : edgeLevel G b H {x,y} = height G b x := by
  have yn := (s _ _ xy).mp xh
  have m : ({x,y} : Finset V) ∩ H = {x} := by
    ext i
    simp only [mem_inter,mem_insert,mem_singleton]
    grind
  rw [edgeLevel,m,sum_singleton]

theorem Model.volume_step (h : Model G b K) (s : Split G H) (uh : u ∈ H)
    (ha : 2 < height G b u) :
    height G b u ≤ ∑ t ∈ sideLevels G b H with t < height G b u, 4 * volume G b H t * t := by
  classical
  let a := height G b u
  let L := (sideLevels G b H).filter (fun t => t < a)
  let A := H.filter (fun x => a ≤ height G b x)
  let φ (t : ℝ) (e : Finset V) := if edgeLevel G b H e = t then 4 * b e * t else 0
  have f : a ≤ ∑ e ∈ boundaryEdges G H A, ∑ t ∈ L, φ t e := by
    apply h.front_sum s (filter_subset _ _) (fun _ m => (mem_filter.mp m).2)
      ha (mem_filter.mpr ⟨uh,le_rfl⟩)
    intro k kh kn y _ eg
    have m : height G b k ∈ L := mem_filter.mpr ⟨mem_image.mpr ⟨k,kh,rfl⟩,
      lt_of_not_ge fun p => kn (mem_filter.mpr ⟨kh,p⟩)⟩
    simp [φ,s.level kh eg,Finset.sum_ite_eq,m]
  rw [sum_comm] at f
  apply f.trans
  apply sum_le_sum
  intro t ht
  have p : 0 ≤ t := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
    exact h.h_nn _
  calc
    _ ≤ ∑ e ∈ G, φ t e := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro e eg _
      dsimp [φ]
      split
      · have := h.edge_nn _ eg
        positivity
      exact le_rfl
    _ = _ := by rw [volume,mul_sum,sum_mul,sum_filter]

theorem height_product (L : Finset ℝ) (d : ℝ → ℝ) (p : ∀ t, 0 ≤ d t)
    (pos : ∀ t ∈ L, 0 ≤ t) (step : ∀ a ∈ L, 2 < a → a ≤ ∑ t ∈ L with t < a, 4 * d t * t) :
    2 + (∑ t ∈ L, 4 * d t * t) ≤ 2 * ∏ t ∈ L, (1 + 4 * d t) := by
  classical
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    rcases L.eq_empty_or_nonempty with rfl|f
    · simp
    let a := L.max' f
    have mem : a ∈ L := max'_mem _ f
    have eq : L.filter (fun t => t < a) = L.erase a := by
      ext t
      rw [mem_filter,mem_erase]
      exact ⟨fun ⟨m,l⟩ => ⟨l.ne,m⟩,fun ⟨ne,m⟩ => ⟨m,lt_of_le_of_ne (le_max' _ _ m) ne⟩⟩
    have small : ∀ t ∈ L.erase a, 2 < t → t ≤ ∑ i ∈ L.erase a with i < t, 4 * d i * i := by
      intro t m l
      have le : t ≤ a := le_max' _ _ (mem_of_mem_erase m)
      have e : (L.erase a).filter (fun i => i < t) = L.filter (fun i => i < t) := by
        ext i
        simp only [mem_filter,mem_erase]
        exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨(h.2.trans_le le).ne,h.1⟩,h.2⟩⟩
      rw [e]
      exact step _ (mem_of_mem_erase m) l
    have r := ih _ (erase_ssubset mem) (fun t h => pos t (mem_of_mem_erase h)) small
    have pa : 0 ≤ ∑ t ∈ L.erase a, 4 * d t * t := by
      apply sum_nonneg
      intro t ht
      have := p t
      have := pos t (mem_of_mem_erase ht)
      positivity
    have s : a ≤ 2 * ∏ t ∈ L.erase a, (1 + 4 * d t) := by
      refine le_trans ?_ r
      rcases le_or_gt a 2 with l|l
      · exact l.trans (le_add_of_nonneg_right pa)
      have x := step a mem l
      rw [eq] at x
      linarith
    rw [← add_sum_erase _ _ mem,← mul_prod_erase _ _ mem]
    linarith [mul_le_mul_of_nonneg_left s (p a)]

theorem Model.product_bound (h : Model G b K) (s : Split G H) (uh : u ∈ H) :
    height G b u ≤
      2 * ∏ t ∈ sideLevels G b H with t < height G b u, (1 + 4 * volume G b H t) := by
  classical
  let L := (sideLevels G b H).filter (fun t => t < height G b u)
  have pos (t) (ht : t ∈ L) : 0 ≤ t := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
    exact h.h_nn _
  have step (t) (ht : t ∈ L) (p : 2 < t) :
      t ≤ ∑ i ∈ L with i < t, 4 * volume G b H i * i := by
    obtain ⟨m,l⟩ := mem_filter.mp ht
    have eq : L.filter (fun i => i < t) = (sideLevels G b H).filter (fun i => i < t) := by
      ext i
      simp only [L,mem_filter]
      exact ⟨fun r => ⟨r.1.1,r.2⟩,fun r => ⟨⟨r.1,r.2.trans l⟩,r.2⟩⟩
    rw [eq]
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    exact h.volume_step s hx p
  apply le_trans _ (height_product L _ (h.vol_nn H) pos step)
  rcases le_or_gt (height G b u) 2 with le|gt
  · apply le.trans (le_add_of_nonneg_right _)
    apply sum_nonneg
    intro i m
    have := h.vol_nn H i
    have := pos i m
    positivity
  exact (h.volume_step s uh gt).trans (le_add_of_nonneg_left (by norm_num))

theorem Model.volume_sum (h : Model G b K) (s : Split G H) :
    ∑ t ∈ sideLevels G b H, volume G b H t = ∑ e ∈ G, b e := by
  classical
  simp only [volume,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e eg
  have mem : edgeLevel G b H e ∈ sideLevels G b H := by
    obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (h.graph _ eg)
    by_cases xh : x ∈ H
    · exact mem_image.mpr ⟨x,xh,(s.level xh eg b).symm⟩
    rw [pair_comm]
    rw [pair_comm] at eg
    have yh := (s y x eg).mpr xh
    exact mem_image.mpr ⟨y,yh,(s.level yh eg b).symm⟩
  simp [Finset.sum_ite_eq,mem]

end MatchingRatio
