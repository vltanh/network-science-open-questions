module

public import CliqueSubdivisions.GoodStep

/-! Joint hitting times and the fixed-edge clique distribution. -/

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {n k : ℕ}

theorem occurs_mono (H : SimpleGraph (Fin k)) : Monotone (occurs (n := n) H) := by
  rintro S T h ⟨l,⟨M⟩⟩
  let path (i j) (hij : H.Adj i j) : Route (host T) (M.root i) (M.root j) l :=
    let p := M.path i j hij
    ⟨p.len,p.pos,p.bound,p.atStep,p.start,p.finish,
      fun t ht => host_mono h (p.adj t ht),p.inj⟩
  exact ⟨l,⟨⟨M.root,path,M.clear,M.separate⟩⟩⟩

private theorem same_time {H : SimpleGraph (Fin k)} {D : ℕ} {L : ℕ → ℕ → ℕ}
    {π : Ordering n} (hs : success H D L π) (t : ℝ) :
    byTime D (hubs D (demand H D)) π t ↔ byTime D (occurs H) π t := by
  obtain ⟨m,hf,hg,_⟩ := hs
  constructor
  · rintro ⟨i,hi,hc⟩
    exact ⟨m,hg,first_unique hi hf ▸ hc⟩
  · rintro ⟨i,hi,hc⟩
    exact ⟨m,hf,first_unique hi hg ▸ hc⟩

private theorem failure_limit {H : SimpleGraph (Fin k)} {D : ℕ}
    (hH : ∀ i, 2 ≤ deg H i) (ha : Antitone (deg H)) (hd : ∀ i, deg H i ≤ D)
    (hD : 4 ≤ D) (hb : 0 < demand H D)
    {B : ∀ n, ℝ → EdgeSet n → Prop} (hm : CoreMoments D B)
    {L : ℕ → ℕ → ℕ} (hp : ProfileControl H D L) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n => ¬ success H D L π))
      atTop (𝓝 0) := by
  have hs : Tendsto (fun n => prob uniformOrder (success (n := n) H D L)) atTop (𝓝 1) :=
    first_success H D hH ha hd hD hb B hm L hp
  simpa only [prob_not (uniform_sum _),sub_self] using hs.const_sub 1

private theorem transfer {A B C : ∀ n, Ordering n → Prop} {z : ℝ}
    (hA : Tendsto (fun n => prob uniformOrder (A n)) atTop (𝓝 z))
    (hC : Tendsto (fun n => prob uniformOrder (C n)) atTop (𝓝 0))
    (h : ∀ n π, ¬ C n π → (A n π ↔ B n π)) :
    Tendsto (fun n => prob uniformOrder (B n)) atTop (𝓝 z) := by
  have lower := hA.sub hC
  have upper := hA.add hC
  rw [sub_zero] at lower
  rw [add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lower upper
  · intro n
    refine sub_le_iff_le_add.mpr (prob_add uniform_nonneg ?_)
    exact fun π ha hb => by_contra fun hc => hb ((h n π hc).mp ha)
  · intro n
    apply prob_add uniform_nonneg
    exact fun π hb ha => by_contra fun hc => ha ((h n π hc).mpr hb)

theorem joint_hit_limit {ι : Type} [Fintype ι] {v : ι → ℕ}
    (H : ∀ i, SimpleGraph (Fin (v i))) (D : ι → ℕ)
    (hH : ∀ i j, 2 ≤ deg (H i) j) (ha : ∀ i, Antitone (deg (H i)))
    (hd : ∀ i j, deg (H i) j ≤ D i) (hD : ∀ i, 4 ≤ D i)
    (hb : ∀ i, 0 < demand (H i) (D i))
    (B : ∀ (_ : ι) n, ℝ → EdgeSet n → Prop) (hm : ∀ i, CoreMoments (D i) (B i))
    (L : ι → ℕ → ℕ → ℕ) (hp : ∀ i, ProfileControl (H i) (D i) (L i))
    (F : (ι → ℝ) → ℝ) (hc : Continuous F)
    (hz : ∀ x, (∃ i, x i ≤ 0) → F x = 0)
    (hpos : PositiveLaw D (fun i => demand (H i) (D i)) F)
    (t : ℕ → ι → ℝ) (x : ι → ℝ) (ht : ∀ i, Tendsto (fun n => t n i) atTop (𝓝 (x i))) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      ∀ i, byTime (D i) (occurs (H i)) π (t n i))) atTop (𝓝 (F x)) := by
  have h1 := joint_count_limit D (fun i => demand (H i) (D i)) hD F hc hz hpos t x ht
  have h2 := rare_union (fun n => uniformOrder (n := n.choose 2))
    (fun _ => uniform_nonneg)
    (fun i n π => ¬ success (n := n) (H i) (D i) (L i) π)
    (fun i => failure_limit (hH i) (ha i) (hd i) (hD i) (hb i) (hm i) (hp i))
  apply transfer h1 h2
  intro n π hn
  exact forall_congr' fun i => same_time
    (show success (H i) (D i) (L i) π from by_contra fun h => hn ⟨i,h⟩) _

theorem clique_hit_limit (D : ℕ) (hD : 4 ≤ D)
    (B : ∀ n, ℝ → EdgeSet n → Prop) (hm : CoreMoments D B)
    (L : ℕ → ℕ → ℕ) (hp : ProfileControl (⊤ : SimpleGraph (Fin (D+1))) D L)
    (t : ℕ → ℝ) (x : ℝ) (ht : Tendsto t atTop (𝓝 x)) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      byTime D (occurs (⊤ : SimpleGraph (Fin (D+1)))) π (t n)))
      atTop (𝓝 (tail (intensity D x) (D+1))) := by
  let H := (⊤ : SimpleGraph (Fin (D+1)))
  have hd (i : Fin (D+1)) : deg H i = D := by simp [H,clique_degree]
  have hb : demand H D = D+1 := by simp [H,clique_demand]
  have hs := failure_limit (H := H) (D := D)
    (fun i => by rw [hd]; omega) (fun i j _ => by rw [hd,hd])
    (fun i => (hd i).le) hD (by rw [hb]; omega) hm hp
  have ht' := count_limit D (demand H D) hD (by rw [hb]; omega) B hm t x ht
  have h := transfer (B := fun n π => byTime D (occurs H) π (t n)) ht' hs
    (fun n π hn => same_time (not_not.mp hn) (t n))
  rwa [hb] at h

theorem fixed_edge_limit (D : ℕ) (hD : 4 ≤ D)
    (B : ∀ n, ℝ → EdgeSet n → Prop) (hm : CoreMoments D B)
    (L : ℕ → ℕ → ℕ) (hp : ProfileControl (⊤ : SimpleGraph (Fin (D+1))) D L)
    (m : ℕ → ℕ) (x : ℝ) (ht : Tendsto (fun n => rescaled n D (m n)) atTop (𝓝 x)) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      occurs (⊤ : SimpleGraph (Fin (D+1))) (reveal π (m n))))
      atTop (𝓝 (tail (intensity D x) (D+1))) := by
  apply (clique_hit_limit D hD B hm L hp _ _ ht).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply prob_congr
  intro π
  exact ⟨step_of_byTime hn (occurs_mono _) le_rfl,byTime_of_step hn le_rfl⟩

end

end CliqueSubdivisions
