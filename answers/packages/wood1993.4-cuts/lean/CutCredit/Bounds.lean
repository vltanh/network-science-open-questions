module

public import CutCredit.Credit

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CutCredit

variable {V : Type}

/-- A direct arc and a two-edge path separate the bounds with affordable costs. See `thm:fork`. -/
theorem triangle (R : ℝ) (hr : 1 ≤ R) :
    (∀ a b x y g p q, fork a b x y g p q R → 1 ≤ R * (2*b+x+y)) ∧
    fork 1 0 (1/R) 0 1 (1-1/R) 0 R ∧ fork 1 0 1 0 1 0 0 R ∧
    (∀ a b x y : ℝ, 0 ≤ b → jump false a 0 ≤ y → jump false 0 (1-a) ≤ x →
      1 ≤ 2*b+x+y) := by
  have k : 0 < R := by linarith
  have a : 0 ≤ 1/R := by positivity
  have b : 1/R ≤ 1 := (div_le_iff₀ k).mpr (by linarith)
  have e : R * (1/R) = 1 := by field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b x y g p q h
    obtain ⟨_,tb,_,_,_,_,_,u,v,w,hb⟩ := h
    nlinarith [tb.1, mul_nonneg (sub_nonneg.mpr hr) tb.1,
      mul_nonneg k.le (sub_nonneg.mpr v), mul_nonneg k.le (sub_nonneg.mpr w)]
  · rw [one_div] at a b e
    norm_num [fork,box]
    repeat' first | constructor | linarith
  · norm_num [fork,box]
    linarith
  · intro a b x y hb hx hy
    have xx : 1 - min 1 a ≤ y := by simpa [jump] using hx
    have yy : 1 - min 1 (1-a) ≤ x := by simpa [jump] using hy
    linarith [min_le_right (1:ℝ) a, min_le_right (1:ℝ) (1-a)]

private theorem partition (S : Finset ℝ) (hn : ∀ t ∈ S, 0 ≤ t) :
    ∃ w : ℝ → ℝ, (∀ t ∈ S, 0 ≤ w t) ∧
      (∀ u ∈ S, ∑ t ∈ S, (if t ≤ u then w t else 0) = u) := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a S h ih =>
    have ha : a ∉ S := fun he => lt_irrefl a (h a he)
    obtain ⟨w,hw,hs⟩ := ih (fun t ht => hn _ (mem_insert_of_mem ht))
    have le : ∑ t ∈ S, w t ≤ a := by
      by_cases he : S.Nonempty
      · let b := S.max' he
        have hb := hs b (S.max'_mem he)
        have eq : ∑ t ∈ S, w t = b := by
          conv_rhs => rw [← hb]
          exact sum_congr rfl fun t ht => (ite_eq_left_iff.mpr
            (fun hh => False.elim (hh (S.le_max' t ht)))).symm
        exact eq.le.trans (h _ (S.max'_mem he)).le
      · rw [not_nonempty_iff_eq_empty.mp he, sum_empty]
        exact hn a (mem_insert_self _ _)
    let v := fun t => if t = a then a - ∑ s ∈ S, w s else w t
    have ve (t) (ht : t ∈ S) : v t = w t := by simp [v,(h t ht).ne]
    refine ⟨v,?_,?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · simpa [v] using sub_nonneg.mpr le
      · exact (ve _ ht).symm ▸ hw t ht
    · intro u hu
      rw [sum_insert ha]
      have eq : ∑ t ∈ S, (if t ≤ u then v t else 0) =
          ∑ t ∈ S, (if t ≤ u then w t else 0) :=
        sum_congr rfl fun t ht => by rw [ve t ht]
      rw [eq]
      rcases mem_insert.mp hu with rfl|hu
      · have b : ∑ t ∈ S, (if t ≤ u then w t else 0) = ∑ t ∈ S, w t :=
          sum_congr rfl fun t ht => by simp [(h t ht).le]
        rw [b]
        simp [v]
      · simp [(h _ hu).not_ge, hs _ hu]

private def part (w : ℝ → ℝ) (x y t : ℝ) := if x < t ∧ t ≤ y then w t else 0

private theorem lengthBound (S : Finset ℝ) (w : ℝ → ℝ)
    (h : ∀ u ∈ S, ∑ t ∈ S, (if t ≤ u then w t else 0) = u)
    (x y a : ℝ) (hx : x ∈ S) (hy : y ∈ S) (ha : 0 ≤ a) (hd : y - x ≤ a) :
    ∑ t ∈ S, part w x y t ≤ a := by
  by_cases he : x ≤ y
  · have eq (t : ℝ) : part w x y t = (if t ≤ y then w t else 0) -
        (if t ≤ x then w t else 0) := by
      by_cases ht : t ≤ x
      · simp [part,ht,ht.trans he, ht.not_gt]
      · simp [part,ht,lt_of_not_ge ht]
    simp_rw [eq]
    rw [sum_sub_distrib, h _ hy, h _ hx]
    exact hd
  have eq (t : ℝ) : part w x y t = 0 := by
    have z : ¬ (x < t ∧ t ≤ y) := fun p => he (p.1.le.trans p.2)
    simp [part, z]
  simp only [eq, sum_const_zero]
  exact ha

/-- A threshold bound for a nonnegative integral budget and costs. See `thm:budget`. -/
theorem budget (E : Type) [Fintype E] (x y u b g : E → ℝ) (r : E → ℕ) (R : ℕ) (I : ℝ)
    (hi : 0 ≤ I) (he : ∀ e, box (x e) ∧ box (y e) ∧ 0 ≤ u e ∧
      0 ≤ b e ∧ 0 ≤ g e ∧ y e - x e ≤ b e + g e)
    (hb : ∑ e, (r e : ℝ) * g e ≤ R)
    (ho : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ A : Finset E, spent r A ≤ R → I ≤ residual x y u t A) :
    I ≤ ((R : ℝ) + 1) * ∑ e, u e * b e := by
  let z := fun e => min (y e) (x e + g e)
  let S : Finset ℝ := insert 1 ((univ.image x ∪ univ.image y) ∪ univ.image z)
  have hz (e) : box (z e) := by
    obtain ⟨hx,hy,_,_,hg,_⟩ := he e
    exact ⟨le_min hy.1 (add_nonneg hx.1 hg), (min_le_left _ _).trans hy.2⟩
  have hS (t) (ht : t ∈ S) : box t := by
    simp only [S,mem_insert,mem_union,mem_image,mem_univ,true_and] at ht
    rcases ht with rfl | ((⟨e,rfl⟩ | ⟨e,rfl⟩) | ⟨e,rfl⟩)
    · exact ⟨zero_le_one,le_rfl⟩
    · exact (he e).1
    · exact (he e).2.1
    · exact hz e
  have hx (e) : x e ∈ S := by simp [S]
  have hy (e) : y e ∈ S := by simp [S]
  have hZ (e) : z e ∈ S := by simp [S]
  obtain ⟨w,hw,hs⟩ := partition S (fun t ht => (hS _ ht).1)
  have hw1 : ∑ t ∈ S, w t = 1 := by
    refine Eq.trans ?_ (hs 1 (mem_insert_self _ _))
    exact sum_congr rfl fun t ht => by simp [(hS _ ht).2]
  let B := (R:ℝ) + 1
  have hp : 0 ≤ B := by unfold B; positivity
  have pt (t : ℝ) (ht : t ∈ S) : B * I * w t ≤
      I * ∑ e, (r e:ℝ) * part w (x e) (z e) t +
      B * ∑ e, u e * part w (z e) (y e) t := by
    let A := univ.filter (fun e => x e < t ∧ t ≤ z e)
    have e1 : ∑ e, (r e:ℝ) * part w (x e) (z e) t = (spent r A:ℝ) * w t := by
      unfold spent A
      rw [Nat.cast_sum, sum_mul, sum_filter]
      simp only [part, mul_ite, mul_zero]
    have e2 : ∑ e, u e * part w (z e) (y e) t = residual x y u t A * w t := by
      unfold residual
      rw [sum_mul]
      apply sum_congr rfl
      intro e _
      have eq : (crosses x y t e ∧ e ∉ A) ↔ z e < t ∧ t ≤ y e := by
        simp only [crosses,A,mem_filter,mem_univ,true_and]
        constructor
        · rintro ⟨⟨a,b⟩,h⟩
          exact ⟨lt_of_not_ge (fun h' => h ⟨a,h'⟩),b⟩
        · rintro ⟨a,b⟩
          have l : x e < t := by
            by_contra! c
            exact a.not_ge (le_min b (c.trans (le_add_of_nonneg_right (he e).2.2.2.2.1)))
          exact ⟨⟨l,b⟩,fun d => a.not_ge d.2⟩
      rw [if_congr eq rfl rfl]
      unfold part
      split <;> simp
    rw [e1,e2,←mul_assoc,←mul_assoc,←add_mul]
    by_cases ht0 : 0 < t
    · apply mul_le_mul_of_nonneg_right _ (hw _ ht)
      by_cases h : spent r A ≤ R
      · exact le_add_of_nonneg_of_le (mul_nonneg hi (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left (ho _ ht0 (hS _ ht).2 A h) hp)
      · have k : B ≤ (spent r A:ℝ) := by
          unfold B
          exact_mod_cast Nat.lt_of_not_ge h
        have d : 0 ≤ residual x y u t A := sum_nonneg fun e _ => by
          split
          · exact (he e).2.2.1
          · exact le_rfl
        rw [mul_comm B I]
        exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left k hi) (mul_nonneg hp d)
    · have h := hs _ ht
      have v : w t ≤ ∑ i ∈ S, (if i ≤ t then w i else 0) := by
        simpa using single_le_sum (s := S) (f := fun i => if i ≤ t then w i else 0)
          (fun i h' => by split <;> first | exact hw i h' | exact le_rfl) ht
      have wt : w t = 0 := le_antisymm (v.trans (h.le.trans (not_lt.mp ht0))) (hw t ht)
      simp [wt]
  have p := sum_le_sum pt
  rw [←mul_sum, hw1, mul_one, sum_add_distrib, ←mul_sum, ←mul_sum, sum_comm, sum_comm
    (s := S) (f := fun t e => u e * part w (z e) (y e) t)] at p
  have h1 : ∑ e, ∑ t ∈ S, (r e:ℝ) * part w (x e) (z e) t ≤ R := by
    refine le_trans (sum_le_sum ?_) hb
    intro e _
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (lengthBound S w hs _ _ _ (hx e) (hZ e)
      (he e).2.2.2.2.1 (by unfold z; linarith [min_le_right (y e) (x e + g e)]))
      (Nat.cast_nonneg _)
  have h2 : ∑ e, ∑ t ∈ S, u e * part w (z e) (y e) t ≤ ∑ e, u e * b e := by
    apply sum_le_sum
    intro e _
    obtain ⟨_,_,hu,hb,_,h⟩ := he e
    rw [←mul_sum]
    refine mul_le_mul_of_nonneg_left (lengthBound S w hs _ _ _ (hZ e) (hy e) hb ?_) hu
    exact sub_le_comm.mp (le_min (by linarith) (by linarith))
  have h := p.trans (add_le_add (mul_le_mul_of_nonneg_left h1 hi)
    (mul_le_mul_of_nonneg_left h2 hp))
  unfold B at h
  linarith

end CutCredit
