module

public import IsomerDelay.Join
public import IsomerDelay.Realize

public section

open Finset

namespace IsomerDelay

variable {V : Type*} {X Y Z F R S : Graph V} {a b c d : V}

variable [Fintype V] {m : ℕ} {r : V → ℕ}

theorem two_cuts : Connected X ↔ (cuts X).card ≤ 2 := by
  classical
  let k := fun (b : Bool) (_ : V) => b
  constructor
  · intro h
    have sub : cuts X ⊆ (univ : Finset Bool).image k := by
      intro s hs
      by_cases ne : Nonempty V
      · obtain ⟨a⟩ := ne
        exact mem_image.mpr ⟨s a, mem_univ _, funext (h s (cut_mem.mp hs) a)⟩
      · exact mem_image.mpr ⟨false, mem_univ _, funext fun a => (ne ⟨a⟩).elim⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  · intro le s hs a b
    by_contra ne
    have other (z : Bool) : s ≠ k z := fun e => ne (by rw [e])
    have diff : k true ≠ k false := fun e => by
      have : true = false := congrFun e a
      contradiction
    have sub : ({s,k true,k false} : Finset (V → Bool)) ⊆ cuts X := by
      simp only [insert_subset_iff, singleton_subset_iff, cut_mem]
      exact ⟨hs,fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    have card := (card_le_card sub).trans le
    simp [card_insert_of_notMem, other, diff] at card

variable [DecidableEq V]

/-- With no individual degree requirements, the cut count determines
how many edges suffice to join the prescribed graph. -/
theorem link_budget (v : Valid F) (sz : mass F = 2*m)
    (bound : (cuts X).card ≤ 2^m * 2) :
    ∃ Y, Valid Y ∧ mass F = mass Y ∧ Connected (X+Y) := by
  induction m generalizing F X with
  | zero =>
    have ok : Connected X := two_cuts.mpr (by simpa using bound)
    exact ⟨F,v,rfl,fun s hs => ok s (closed_add.mp hs).1⟩
  | succ m ih =>
    by_cases ok : Connected X
    · exact ⟨F,v,rfl,fun s hs => ok s (closed_add.mp hs).1⟩
    unfold Connected at ok
    push Not at ok
    obtain ⟨s,hs,a,b,ne⟩ := ok
    obtain ⟨i,j,tail,_,good,rfl⟩ := peel v (by omega)
    simp only [mass_add, edge_mass] at sz
    rw [cut_half hs ne, pow_succ', mul_assoc] at bound
    obtain ⟨Y,vy,size,all⟩ := ih (X := X + edge a b) good (by omega) (by omega)
    refine ⟨edge a b + Y, (edge_ok (fun h => ne (congrArg _ h))).add vy, ?_, ?_⟩
    · simp only [mass_add, edge_mass]
      omega
    · rw [← add_assoc]
      exact all

theorem complete_free (v : Valid F) (sz : mass F = 2*m)
    (bound : (cuts X).card ≤ 2^m * 2)
    (touch : ∀ s, Closed X s → ∀ i j, s i ≠ s j → ∃ c, s c ≠ s i ∧ 0 < degree F c) :
    ∃ T, Valid T ∧ degree T = degree F ∧ Connected (X+T) := by
  obtain ⟨Y,vy,size,goal⟩ := link_budget v sz bound
  clear sz bound
  induction h : (cuts (X+F)).card using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    by_cases hf : Connected (X+F)
    · exact ⟨F,v,rfl,hf⟩
    have two : 2 < (cuts (X+F)).card := lt_of_not_ge fun le => hf (two_cuts.mpr le)
    obtain ⟨U,vu,du,half,_⟩ := merge_given v vy size touch goal hf
    have mt : mass U = mass Y := (show mass U = mass F by simp [mass,du]).trans size
    obtain ⟨T,vt,dt,ok⟩ := ih (cuts (X+U)).card (by omega) vu (by rw [du]; exact touch) mt rfl
    exact ⟨T,vt,dt.trans du,ok⟩

/-- Feasibility of an arbitrary fixed set of edge lower bounds. -/
theorem completion (P : Graph V) (r : V → ℕ) (conn : Prop) :
    (∃ F, Valid F ∧ degree F = r ∧ (conn → Connected (P+F))) ↔
      ∃ m, ∑ i, r i = 2*m ∧ (∀ i, r i ≤ m) ∧
        (conn → (cuts P).card ≤ 2^m * 2 ∧
          ∀ s, Closed P s → ∀ i j, s i ≠ s j → ∃ c, s c ≠ s i ∧ 0 < r c) := by
  constructor
  · rintro ⟨F,v,rfl,ok⟩
    obtain ⟨m,sz,cap⟩ := graph_budget v
    refine ⟨m,sz,cap,fun c => ⟨?_,?_⟩⟩
    · exact (cut_budget P v sz.le).trans (Nat.mul_le_mul_left _ (two_cuts.mp (ok c)))
    · intro s hs i j ne
      obtain ⟨a,b,ns,hp⟩ := crossing (ok c) hs ne v
      exact ⟨a,ns,hp.trans_le (single_le_sum (f := F a) (by simp) (mem_univ b))⟩
  · rintro ⟨m,sz,cap,cond⟩
    obtain ⟨F,v,rfl⟩ := realize sz cap
    by_cases c : conn
    · obtain ⟨T,vt,dt,ok⟩ := complete_free v sz (cond c).1 (cond c).2
      exact ⟨T,vt,dt,fun _ => ok⟩
    · exact ⟨F,v,rfl,fun h => (c h).elim⟩

end IsomerDelay
