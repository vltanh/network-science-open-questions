module

public import TreeCounts.Lift

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TreeCounts

variable {V : Type*} [Fintype V] [DecidableEq V] {A B C G : Matrix V V ℝ} {p : V → ℝ}

private lemma contributions {t x a b : ℝ} (ha : a = 0 ∨ a = 1 ∧ t < x)
    (hb : b = 0 ∨ b = 1 ∧ t < x) :
    (∃ n : ℤ, a+b = n) ∧ (a+b = 0 ∨ 0 < a+b ∧ a+b ≤ 2 ∧ t < x) := by
  rcases ha with rfl|⟨rfl,ha⟩ <;> rcases hb with rfl|⟨rfl,hb⟩
  · exact ⟨⟨0,by norm_num⟩, by norm_num⟩
  · exact ⟨⟨1,by norm_num⟩,.inr ⟨by norm_num, by norm_num,hb⟩⟩
  · exact ⟨⟨1,by norm_num⟩,.inr ⟨by norm_num, by norm_num,ha⟩⟩
  exact ⟨⟨2,by norm_num⟩,.inr ⟨by norm_num, by norm_num,ha⟩⟩

private lemma combine {t x a b c d : ℝ} (ht : 0 ≤ t)
    (ha : a = 0 ∨ a = 1 ∧ t < x) (hb : b = 0 ∨ b = 1 ∧ t < x)
    (hc : c = 0 ∨ c = 1 ∧ t < -x) (hd : d = 0 ∨ d = 1 ∧ t < -x) :
    let z := a+b-(c+d)
    (∃ n : ℤ, z = n) ∧ (z = 0 → a = 0 ∧ c = 0) ∧
    (z = 0 ∨ (0 < z ∧ z ≤ 2 ∧ t < x) ∨ (-2 ≤ z ∧ z < 0 ∧ t < -x)) := by
  obtain ⟨⟨m,hm⟩,h⟩ := contributions ha hb
  obtain ⟨⟨n,hn⟩,h'⟩ := contributions hc hd
  refine ⟨⟨m-n,by push_cast; rw [hm,hn]⟩,?_,?_⟩
  · intro he
    rcases ha with a|⟨a,aa⟩ <;> rcases hc with c|⟨c,cc⟩
    · exact ⟨a,c⟩
    · rcases hd with d|⟨d,_⟩ <;> rcases hb with b|⟨b,bb⟩ <;> exfalso <;> linarith
    · rcases hd with d|⟨d,dd⟩ <;> rcases hb with b|⟨b,_⟩ <;> exfalso <;> linarith
    exfalso
    linarith
  rcases h with h|⟨h1,h2,h3⟩ <;> rcases h' with h'|⟨h1',h2',h3'⟩
  · exact .inl (by linarith)
  · exact .inr (.inr ⟨by linarith,by linarith,h3'⟩)
  · exact .inr (.inl ⟨by linarith,by linarith,h3⟩)
  exfalso
  linarith

noncomputable def flux (p : V → ℝ) (A : Matrix V V ℝ) := liftFlow (A-centre p)
noncomputable def limit (p : V → ℝ) (A : Matrix V V ℝ) :=
  liftBound (A-centre p) (cutoff p A)

lemma flux_nonneg (p : V → ℝ) (A : Matrix V V ℝ) (u v : V × Bool) :
    0 ≤ flux p A u v := by
  unfold flux liftFlow
  split
  · exact le_rfl
  exact le_max_right _ _

lemma limit_nonneg (hp : ∀ i, 0 < p i) (A : Matrix V V ℝ) (u v : V × Bool) :
    0 ≤ limit p A u v := by
  unfold limit liftBound
  split
  · exact cutoff_nn hp A _ _
  exact le_rfl

lemma flux_conserved (ha : Feasible p A) : Conserved (flux p A) := by
  apply lift_conserved (ha.symm.sub (centre_feasible p).symm)
  intro u
  simp only [Matrix.sub_apply,sum_sub_distrib]
  exact sub_eq_zero.mpr (ha.rows u)

lemma step_of_states (hp : ∀ i, 0 < p i) (ha : Feasible p A)
    (hw : ∃ S : Finset (V × Bool), S.Nonempty ∧
      ∀ i ∈ S, ∃ j ∈ S, limit p A i j < flux p A i j) :
    ∃ G, Step p A G := by
  let D := A - centre p
  let T := cutoff p A
  have hd : D.IsHermitian := ha.symm.sub (centre_feasible p).symm
  have hb : ∀ u v, 0 ≤ liftBound D T u v := limit_nonneg hp A
  unfold limit flux at hw
  obtain ⟨H,hc,hh,⟨⟨k,b⟩,⟨l,c⟩,hm⟩⟩ := circulation hw
  have active (u v) : H u v = 0 ∨ H u v = 1 ∧ T u.1 v.1 < liftFlow D u v := by
    rcases hh u v with hz|⟨h1,h2⟩
    · exact .inl hz
    have h3 := (hb u v).trans_lt h2
    rw [liftBound,ite_eq_left h3] at h2
    exact .inr ⟨h1,h2⟩
  have h0 (i j : V) (a : Bool) : H (i,a) (j,a) = 0 := by
    simpa [liftFlow,liftBound] using hh (i,a) (j,a)
  have h1 (i j : V) :
      H (i,true) (j,false) = 0 ∨ H (i,true) (j,false) = 1 ∧ T i j < D i j := by
    simpa [liftFlow,lt_max_iff,not_lt.mpr (cutoff_nn hp A i j),T]
      using active (i,true) (j,false)
  have h2 (i j : V) :
      H (i,false) (j,true) = 0 ∨ H (i,false) (j,true) = 1 ∧ T i j < -D i j := by
    simpa [liftFlow,lt_max_iff,not_lt.mpr (cutoff_nn hp A i j),T]
      using active (i,false) (j,true)
  have hc' (i j : V) := combine (cutoff_nn hp A i j) (h1 i j)
    (show H (j,true) (i,false) = 0 ∨ H (j,true) (i,false) = 1 ∧ T i j < D i j from by
      rw [show D i j = D j i from hd.apply j i,show T i j = T j i from cutoff_symm p A i j]
      exact h1 j i)
    (h2 i j)
    (show H (j,false) (i,true) = 0 ∨ H (j,false) (i,true) = 1 ∧ T i j < -D i j from by
      rw [show D i j = D j i from hd.apply j i,show T i j = T j i from cutoff_symm p A i j]
      exact h2 j i)
  refine ⟨projectFlow H, project_symm H,fun i j => (hc' i j).1,project_zero hc h0,
    ⟨k,l,?_⟩,fun i j => (hc' i j).2.2⟩
  intro heq
  have hn := (hc' k l).2.1 heq
  cases b <;> cases c <;> simp [h0,hn.1,hn.2] at hm

theorem find_step (hp : ∀ i, 0 < p i) (ha : Feasible p A)
    (he : total p * energy (deviation p A) ≤ 8 * pairs V)
    {i j : V} (hi : 16 * pairs V < |A i j - centre p i j|) :
    ∃ G, Step p A G := by
  let D := A - centre p
  let T := cutoff p A
  have ht : (∑ u, ∑ v, liftBound D T u v) < |D i j| := by
    exact ((lift_sum D (cutoff_nn hp A)).trans (cutoff_total A he)).trans_lt hi
  have hs : ∃ u v, (∑ u, ∑ v, liftBound D T u v) < liftFlow D u v := by
    rcases le_total 0 (D i j) with h|h
    · rw [abs_of_nonneg h] at ht
      exact ⟨(i,true),(j,false),ht.trans_le (le_max_left _ _)⟩
    rw [abs_of_nonpos h] at ht
    exact ⟨(i,false),(j,true),ht.trans_le (le_max_left _ _)⟩
  obtain ⟨u,v,huv⟩ := hs
  exact step_of_states hp ha
    (cycle_states (flux_conserved ha) (flux_nonneg p A) (limit_nonneg hp A) huv)

end TreeCounts
