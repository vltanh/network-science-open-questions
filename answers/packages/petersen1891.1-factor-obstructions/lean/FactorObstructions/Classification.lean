module

public import FactorObstructions.Shape

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

def Majority (G : Graph V E) :=
  ∃ A, G.Independent A ∧ Fintype.card V < 2 * A.card

def Reservoir (G : Graph V E) (d : ℝ) (h : ℕ) :=
  ∃ A B T, G.Profile d h A B (fun _ : Unit => T) ∧ T.Nonempty

variable {I : Type*} [Fintype I] {A B : Finset V} {C : I → Finset V}
  {d : ℝ} {h : ℕ} {i : I}

lemma Majority.no_factor (hm : G.Majority) (gl : G.Loopless) : ¬∃ M, G.TwoFactor M := by
  obtain ⟨A,ha,hs⟩ := hm
  rintro ⟨M,m⟩
  have h := RegularOn.count (k := 2) m gl A
  have hc := RegularOn.count (k := 2) m gl Aᶜ
  rw [ha.empty,inter_empty,card_empty] at h
  rw [complement] at hc
  have := card_add_card_compl A
  omega

lemma Obstruction.majority (r : G.Obstruction A B C) (hn : ¬∃ i, (C i).Nonempty) :
    G.Majority := by
  have he (i) : C i = ∅ := not_nonempty_iff_eq_empty.mp (not_exists.mp hn i)
  have ht := r.toRegions.size
  simp [he] at ht
  have := r.excess
  exact ⟨A,r.independent,by omega⟩

lemma Obstruction.reservoir (r : G.Obstruction A B C)
    (gl : G.Loopless) (gc : G.Connected) (gh : G.LargeCuts h)
    (gd : G.DegreeCap d) (hh : 3 ≤ h) (hd : 5 ≤ d) (hs : G.deficit d ≤ d + h - 2)
    (hi : (C i).Nonempty) : G.deficit d = d + h - 2 ∧ G.Reservoir d h := by
  have hh' : 2 ≤ h := by omega
  have hp := r.profile gl gc gh gd hh' hd hs (.inr ⟨i,hi⟩)
  have hr : G.Regions A B (fun _ : Unit => C i) := by
    refine ⟨r.independent,r.separate,fun _ => r.away i,
      fun _ _ _ _ _ => Subsingleton.elim _ _,?_,fun _ _ _ _ _ => Subsingleton.elim _ _⟩
    intro v
    rcases r.total v with ha|hb|⟨j,hj⟩
    · exact .inl ha
    · exact .inr (.inl hb)
    have he := r.unique_region gl gc gh gd hh hd hs hi (show (C j).Nonempty from ⟨v,hj⟩)
    exact .inr (.inr ⟨(),he ▸ hj⟩)
  exact ⟨(r.tight_region gl gc gh gd hh' hd hs hi).1,A,B,C i,
    ⟨hr,hp.gap,hp.empty,hp.full,fun _ => hp.payments i⟩,hi⟩

/-- At the first threshold above the degree cap, the obstruction is an
independent majority or a bipartite side attached across one minimum cut. -/
theorem classification (gl : G.Loopless) (gc : G.Connected) (gh : G.LargeCuts h)
    (gd : G.DegreeCap d) (hh : 3 ≤ h) (hd : 5 ≤ d) (hs : G.deficit d ≤ d + h - 2) :
    (¬∃ M, G.TwoFactor M) ↔
      G.Majority ∨ (G.deficit d = d + h - 2 ∧ G.Reservoir d h) := by
  constructor
  · intro hn
    obtain ⟨I,hi,A,B,C,r⟩ := (criterion gl).mp hn
    let : Fintype I := hi
    by_cases he : ∃ i, (C i).Nonempty
    · obtain ⟨i,hc⟩ := he
      exact .inr (r.reservoir gl gc gh gd hh hd hs hc)
    exact .inl (r.majority he)
  rintro (hm|⟨_,A,B,T,hp,_⟩)
  · exact hm.no_factor gl
  exact hp.obstruction.no_factor gl

universe u v

/-- Base equality with arbitrary two-edge cuts, including singleton pieces. -/
theorem base_shape {V : Type u} {E : Type v} [Fintype V] [Fintype E] {G : Graph V E}
    (gl : G.Loopless) (gc : G.Connected) (gh : G.Bridgeless) (gd : G.DegreeCap d)
    (hd : 5 ≤ d) (hs : G.deficit d = d) :
    (¬∃ M, G.TwoFactor M) ↔
      ∃ (I : Type (max u v)) (_ : Fintype I) (A B : Finset V) (C : I → Finset V),
        G.Profile d 2 A B C := by
  have h₂ : G.LargeCuts 2 := by
    intro S h
    have := gh S
    exact card_eq_zero.mp (by omega)
  constructor
  · intro hn
    obtain ⟨I,hi,A,B,C,r⟩ := (criterion gl).mp hn
    let : Fintype I := hi
    exact ⟨I,hi,A,B,C,r.profile gl gc h₂ gd le_rfl hd (by norm_num; linarith) (.inl rfl)⟩
  rintro ⟨I,hi,A,B,C,r⟩
  let : Fintype I := hi
  exact r.obstruction.no_factor gl

end FactorObstructions.Graph
