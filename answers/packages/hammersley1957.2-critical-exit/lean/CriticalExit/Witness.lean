module

public import CriticalExit.Thinning
public import CriticalExit.Test

@[expose] public section

open Finset
open scoped Classical
namespace CriticalExit

variable {V I : Type*}

lemma core_mem {g : I → Bond V} {B : Finset V} {x : V} (o : Finset I) (hx : x ∈ B) :
    x ∈ core g o B x := mem_filter.mpr ⟨hx,.start⟩

lemma singleton_reach (g : I → Bond V) (o : Finset I) (B : Finset V) (x : V) :
    reach g o B {x} = core g o B x := by
  ext y
  simp [reach, core]

lemma prob_mono {s : Finset I} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {A B : Finset I → Prop} (h : ∀ o ⊆ s, A o → B o) :
    prob p s A ≤ prob p s B := by
  rw [← avg_prob, ← avg_prob]
  refine avg_mono hp fun o ho => ?_
  split
  next ha => simp [h o ho ha]
  next => split <;> simp

namespace Medium
variable (G : Medium V I) {x y : V} {n : ℕ}

lemma ball_grow (x : V) (n : ℕ) : G.ball x n ⊆ G.ball x (n+1) := fun y h =>
  (G.ball_step x n y).mpr (Or.inl h)

lemma grow_out {U W : Finset V} (h : U ⊆ W) : G.incident U ⊆ G.incident W := by
  intro i hi
  obtain ⟨x,hx,he⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨x,h hx,he⟩

lemma one_more {u v : V} {i : I} (h : u ∈ G.ball x n) (he : (G.edge i).allows u v) :
    v ∈ G.ball x (n+1) := (G.ball_step x n v).mpr (.inr ⟨u,h,i,he⟩)

theorem geodesic (h : y ∈ G.ball x (n+1)) :
    ∃ t ⊆ G.incident (G.ball x n), #t ≤ n+1 ∧ Wet G.edge t (G.ball x n) x y := by
  induction n generalizing y with
  | zero =>
    rcases (G.ball_step x 0 y).mp h with e|⟨z,hz,i,he⟩
    · have eq : y = x := by simpa [ball] using e
      exact ⟨∅,empty_subset _, by simp, eq ▸ Wet.start⟩
    · have eq : z = x := by simpa [ball] using hz
      subst z
      refine ⟨{i},singleton_subset_iff.mpr ?_, by simp, .step .start hz (mem_singleton_self _) he⟩
      exact mem_biUnion.mpr ⟨x,hz,(G.lists x i).mpr ⟨y,he⟩⟩
  | succ n ih =>
    have sub := G.ball_grow x n
    rcases (G.ball_step x (n+1) y).mp h with e|⟨z,hz,i,he⟩
    · obtain ⟨t,ht,s,w⟩ := ih e
      exact ⟨t,Subset.trans ht (G.grow_out sub),by omega,w.mono (Subset.refl _) sub⟩
    · obtain ⟨t,ht,s,w⟩ := ih hz
      have hi : i ∈ G.incident (G.ball x (n+1)) :=
        mem_biUnion.mpr ⟨z,hz,(G.lists z i).mpr ⟨y,he⟩⟩
      refine ⟨insert i t,insert_subset hi (Subset.trans ht (G.grow_out sub)),?_,
        .step (w.mono (subset_insert _ _) sub) hz (mem_insert_self _ _) he⟩
      exact (card_insert_le _ _).trans (Nat.succ_le_succ s)

theorem layer_bound {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (x : V) (n : ℕ) :
    #(G.layer x n) * p^(n+1) ≤
      exits G.edge (G.incident (G.ball x n)) p (G.ball x n) (G.layer x n) x := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨t,ht,hs,hw⟩ := G.geodesic (mem_sdiff.mp hy).1
  apply le_trans (pow_le_pow_of_le_one hp.1 hp.2 hs)
  rw [← retain p ht]
  exact prob_mono hp fun o _ ho => hw.mono ho (Subset.refl _)

/-- The reached set has a spanning witness with one bond per nonroot vertex.
Every reached vertex lies at distance at most the size of that witness. -/
theorem span_witness (o : Finset I) {U : Finset V} (hx : x ∈ U) :
    ∃ t ⊆ o, #t + 1 ≤ #(core G.edge o U x) ∧
      core G.edge o U x ⊆ G.ball x (#(core G.edge o U x) - 1) ∧
      core G.edge o U x ⊆ core G.edge t U x := by
  let ok := fun C : Finset V => x ∈ C ∧ C ⊆ G.ball x (#C - 1) ∧
    ∃ t ⊆ o, #t + 1 ≤ #C ∧ C ⊆ core G.edge t U x
  let P := U.powerset.filter ok
  have ne : P.Nonempty := by
    refine ⟨{x}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx), ?_⟩⟩
    exact ⟨mem_singleton_self _,singleton_subset_iff.mpr (G.center x _),∅,empty_subset _,
      by simp,singleton_subset_iff.mpr (core_mem _ hx)⟩
  obtain ⟨C,hC,hmax⟩ := P.exists_max_image card ne
  obtain ⟨sub,hxc,r,t,ht,hs,hw⟩ := mem_filter.mp hC
  have cu := mem_powerset.mp sub
  have cl {u v : V} {i : I} (hu : u ∈ C) (hv : v ∈ U)
      (hi : i ∈ o) (ha : (G.edge i).allows u v) : v ∈ C := by
    by_contra nv
    have eq : #(insert v C) - 1 = (#C - 1) + 1 := by
      have e := card_pos.mpr (show C.Nonempty from ⟨u,hu⟩)
      rw [card_insert_of_notMem nv]
      omega
    have mem : insert v C ∈ P := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv cu), mem_insert_of_mem hxc,
        ?_, insert i t,insert_subset hi ht,?_,?_⟩
      · rw [eq]
        exact insert_subset (G.one_more (r hu) ha) (Subset.trans r (G.ball_grow _ _))
      · rw [card_insert_of_notMem nv]
        exact Nat.succ_le_succ ((card_insert_le _ _).trans hs)
      · have keep (z) (hz : z ∈ C) : Wet G.edge (insert i t) U x z :=
          (mem_filter.mp (hw hz)).2.mono (subset_insert _ _) (Subset.refl _)
        exact insert_subset (mem_filter.mpr ⟨hv,.step (keep _ hu) (cu hu) (mem_insert_self _ _) ha⟩)
          (fun z hz => mem_filter.mpr ⟨cu hz, keep _ hz⟩)
    have h := hmax _ mem
    rw [card_insert_of_notMem nv] at h
    omega
  have e : core G.edge o U x = C := by
    refine Subset.antisymm ?_ fun v hv => mem_filter.mpr ⟨cu hv,
      (mem_filter.mp (hw hv)).2.mono ht (Subset.refl _)⟩
    intro v hv
    obtain ⟨vu,w⟩ := mem_filter.mp hv
    clear hv
    induction w with
    | start => exact hxc
    | step _ hu hi ha ih => exact cl (ih hu) vu hi ha
  rw [e]
  exact ⟨t,ht,hs,r,hw⟩

end Medium
end CriticalExit
