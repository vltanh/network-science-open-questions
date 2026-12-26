module

public import FactorObstructions.Assemble

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

/-- Minimum number of vertices omitted by a packing. -/
noncomputable def omissions (G : Graph V E) :=
  sInf {k : ℕ | ∃ M, G.Packing M ∧ G.miss M = k}

lemma best (G : Graph V E) : ∃ M, G.Packing M ∧ G.miss M = G.omissions := by
  let K := {k : ℕ | ∃ M, G.Packing M ∧ G.miss M = k}
  have he : K.Nonempty := ⟨_,∅,fun _ => .inl (by simp),rfl⟩
  exact Nat.sInf_mem he

lemma Packing.lower (hm : G.Packing M) : G.omissions ≤ G.miss M :=
  Nat.sInf_le (s := {k : ℕ | ∃ M, G.Packing M ∧ G.miss M = k}) ⟨M,hm,rfl⟩

lemma omissions_zero : G.omissions = 0 ↔ ∃ M, G.TwoFactor M := by
  constructor
  · intro h
    obtain ⟨M,hm,he⟩ := G.best
    exact ⟨M,hm.factor (by omega)⟩
  rintro ⟨M,m⟩
  have hm : G.Packing M := fun v => .inr (m v)
  have hh : G.miss M = 0 := by
    have he : (univ.filter fun v => (M ∩ G.star v).card = 0) = ∅ := by
      ext v
      simp only [mem_filter,m v]
      simp
    rw [miss,he,card_empty]
  exact Nat.eq_zero_of_le_zero (hm.lower.trans hh.le)

theorem decompose (gl : G.Loopless) :
    G.omissions = ∑ S ∈ G.blocks, (G.piece S).omissions := by
  apply le_antisymm
  · choose X hx he using fun S => (G.piece S).best
    have ha := G.assembled X
    have hm := ha.packing.mpr (fun S _ => hx S)
    rw [← sum_congr (s₁ := G.blocks) rfl (fun S _ => he S),← ha.miss]
    exact hm.lower
  obtain ⟨M,hm,he⟩ := G.best
  have ha := hm.local gl
  rw [← he,ha.miss]
  exact sum_le_sum fun S hs => (ha.packing.mp hm S hs).lower

variable {d : ℕ}

omit [Fintype V] in
lemma RegularOn.cap (gd : G.RegularOn univ d) : G.DegreeCap d := by
  intro v
  have h := gd v
  rw [univ_inter] at h
  exact Nat.cast_le.mpr h.le

lemma local_loss (gl : G.Loopless) (gd : G.RegularOn univ d) (hd : 4 ≤ d)
    (hs : S ∈ G.blocks) : d * (G.piece S).omissions ≤ (G.cut S).card := by
  obtain ⟨M,hm,hb⟩ := loss (piece_loopless gl S) (bridgeless_piece hs)
    (gd.cap.piece S) (by exact_mod_cast hd)
  rw [charged_piece gl gd] at hb
  have ht : d * (G.piece S).miss M ≤ (G.cut S).card := by exact_mod_cast hb
  exact le_trans (Nat.mul_le_mul_left d hm.lower) ht

theorem primitive_local (gl : G.Loopless) (gd : G.RegularOn univ d) (ho : Odd d)
    (hd : 5 ≤ d) :
    G.Primitive d ↔ ∃ S ∈ G.blocks, d ≤ (G.cut S).card ∧ ¬∃ M, (G.piece S).TwoFactor M := by
  rw [primitive_iff gl gd ho (by omega),← omissions_zero,← ne_eq,← Nat.pos_iff_ne_zero,
    decompose gl,sum_pos_iff]
  constructor
  · rintro ⟨S,hs,hp⟩
    have hh := local_loss gl gd (by omega) hs
    exact ⟨S,hs,le_trans (Nat.le_mul_of_pos_right _ hp) hh,
      fun he => hp.ne' (omissions_zero.mpr he)⟩
  rintro ⟨S,hs,_,hn⟩
  exact ⟨S,hs,Nat.pos_of_ne_zero fun he => hn (omissions_zero.mp he)⟩

end FactorObstructions.Graph
