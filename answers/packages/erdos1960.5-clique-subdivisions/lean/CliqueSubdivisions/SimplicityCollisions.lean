module

public import CliqueSubdivisions.SimplicityMatching

@[expose] public section

namespace CliqueSubdivisions.Simplicity

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {m : ℕ}

abbrev Pair (m : ℕ) := Slot m × Slot m
abbrev Pairs (m : ℕ) := Finset (Pair m)

def Valid (D : Pairs m) := ∀ p ∈ D, p.1 ≠ p.2 ∧ p.swap ∈ D

def Double (π : Shuffle m) (p q : Pair m) :=
  p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ mate π p.1 = q.1 ∧ mate π p.2 = q.2

def Good (D : Pairs m) (π : Shuffle m) :=
  (∀ p ∈ D, mate π p.1 ≠ p.2) ∧ (∀ p ∈ D, ∀ q ∈ D, ¬ Double π p q)

def accept (D : Pairs m) := avg (fun π => bit (Good D π))

private def loops (C : Pairs m) (π : Shuffle m) :=
  ∑ p ∈ C, bit (mate π p.1 = p.2)

private def doubles (C D : Pairs m) (π : Shuffle m) :=
  ∑ r ∈ C ×ˢ D, bit (Double π r.1 r.2)

private lemma loops_nonneg (C : Pairs m) (π : Shuffle m) : 0 ≤ loops C π :=
  sum_nonneg fun _ _ => bit_nonneg _

private lemma doubles_nonneg (C D : Pairs m) (π : Shuffle m) : 0 ≤ doubles C D π :=
  sum_nonneg fun _ _ => bit_nonneg _

private lemma loops_bound (hN : 64 ≤ slots m) (C : Pairs m) :
    avg (loops C) ≤ C.card * (1 / (slots m - 1)) := by
  unfold loops
  rw [avg_sum, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun p _ => single_bound hN _ _

private lemma doubles_bound (hN : 64 ≤ slots m) {C : Pairs m}
    (hC : ∀ p ∈ C, p.1 ≠ p.2) (D : Pairs m) :
    avg (doubles C D) ≤ C.card * D.card * (1 / (slots m - 1) / (slots m - 3)) := by
  unfold doubles
  rw [avg_sum, ← Nat.cast_mul, ← card_product, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  rintro ⟨p,q⟩ h
  by_cases he : q.1 = p.2
  · have hn (π : Shuffle m) : ¬ Double π p q := fun h => h.2.1 he.symm
    simp only [bit_no (hn _), avg_const]
    have : 0 < slots m - 1 := by linarith
    have : 0 < slots m - 3 := by linarith
    positivity
  refine le_trans (avg_mono fun π => bit_mono ?_)
    (double_bound hN p.1 p.2 q.1 q.2 (hC p (mem_product.mp h).1) he)
  exact fun h => h.2.2

private lemma count_witnesses {ι : Type} {T W : Finset ι} {P : ι → Prop}
    (hs : W ⊆ T) (hp : ∀ j ∈ W, P j) : (W.card : ℝ) ≤ ∑ j ∈ T, bit (P j) := by
  calc
    (W.card : ℝ) = ∑ j ∈ W, bit (P j) := by
      rw [sum_congr rfl (fun j hj => bit_yes (hp j hj)), sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => bit_nonneg _

private lemma reverse_double {π : Shuffle m} {p q : Pair m} (h : Double π p q) : Double π q p :=
  ⟨h.2.1.symm, h.1.symm, by rw [← h.2.2.1, mate_mate], by rw [← h.2.2.2, mate_mate]⟩

private lemma flip_double {π : Shuffle m} {p q : Pair m} (h : Double π p q) :
    Double π p.swap q.swap := ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

private lemma loop_witness {D : Pairs m} (hD : Valid D) {π : Shuffle m} {p : Pair m}
    (hp : p ∈ D) (he : mate π p.1 = p.2) : 2 ≤ loops D π := by
  have hs : ({p,p.swap} : Pairs m) ⊆ D := by
    simp [insert_subset_iff, hp, (hD p hp).2]
  have h : ∀ q ∈ ({p,p.swap} : Pairs m), mate π q.1 = q.2 := by
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact he
    simp [← he]
  have hcard : p ≠ p.swap := fun h => (hD p hp).1 (congrArg Prod.fst h)
  simpa only [loops, card_pair hcard, Nat.cast_ofNat] using count_witnesses hs h

private lemma double_witness {D : Pairs m} (hD : Valid D) {π : Shuffle m} {p q : Pair m}
    (hp : p ∈ D) (hq : q ∈ D) (he : Double π p q) : 4 ≤ doubles D D π := by
  let W : Finset (Pair m × Pair m) := {(p,q),(p.swap,q.swap),(q,p),(q.swap,p.swap)}
  have hs : W ⊆ D ×ˢ D := by
    simp [W, insert_subset_iff, hp, hq, (hD p hp).2, (hD q hq).2]
  have h : ∀ r ∈ W, Double π r.1 r.2 := by
    intro r hr
    simp only [W, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact he
    · exact flip_double he
    · exact reverse_double he
    exact flip_double (reverse_double he)
  have ha : p ≠ p.swap := fun h => (hD p hp).1 (congrArg Prod.fst h)
  have hb : q ≠ q.swap := fun h => (hD q hq).1 (congrArg Prod.fst h)
  have hc : p ≠ q := fun h => mate_ne π p.1 (he.2.2.1.trans (congrArg Prod.fst h).symm)
  have hd : p ≠ q.swap := fun h => he.1 (congrArg Prod.fst h)
  have hf : p.swap ≠ q := fun h => he.2.1 (congrArg Prod.fst h)
  have hg : p.swap ≠ q.swap := fun h => hc (by simpa using congrArg Prod.swap h)
  have hcard : W.card = 4 := by
    unfold W
    rw [card_insert_of_notMem (by simp [ha,hc,hd]), card_insert_of_notMem (by simp [hf,hg]),
      card_pair (by simp [hb])]
  simpa only [doubles, hcard, Nat.cast_ofNat] using count_witnesses hs h

private lemma loss_low {D : Pairs m} (hD : Valid D) (π : Shuffle m) :
    1 - bit (Good D π) ≤ (1/2) * loops D π + (1/4) * doubles D D π := by
  have hl := loops_nonneg D π
  have hd := doubles_nonneg D D π
  by_cases h : Good D π
  · rw [bit_yes h, sub_self]; positivity
  rw [bit_no h, sub_zero]
  unfold Good at h
  push Not at h
  by_cases he : ∀ p ∈ D, mate π p.1 ≠ p.2
  · obtain ⟨p,hp,q,hq,hpq⟩ := h he
    linarith only [hl, double_witness hD hp hq hpq]
  push Not at he
  obtain ⟨p,hp,hp'⟩ := he
  linarith only [hd, loop_witness hD hp hp']

lemma accept_pos {D : Pairs m} (hD : Valid D) (hN : 64 ≤ slots m)
    (hc : (D.card : ℝ) ≤ slots m) : 1/8 ≤ accept D := by
  have h := avg_mono (loss_low hD)
  rw [avg_sub, avg_const, avg_add, avg_mul, avg_mul] at h
  have hl := loops_bound hN D
  have hd := doubles_bound hN (fun p hp => (hD p hp).1) D
  have h₁ : 0 < slots m - 1 := by linarith
  have h₃ : 0 < slots m - 3 := by linarith
  have hll : avg (loops D) ≤ 17/16 := by
    refine hl.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ h₁, mul_one]
    linarith
  have hdd : avg (doubles D D) ≤ 5/4 := by
    refine hd.trans ?_
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ h₃, div_le_iff₀ h₁, mul_one]
    have hs := mul_self_le_mul_self (Nat.cast_nonneg _) hc
    nlinarith only [hs, hN, sq_nonneg (slots m - 64)]
  unfold accept
  linarith only [h,hll,hdd]

lemma accept_nonneg (D : Pairs m) : 0 ≤ accept D := avg_bit_nonneg _

lemma accept_one (D : Pairs m) : accept D ≤ 1 := avg_bit_one _

lemma accept_anti {O D : Pairs m} (h : O ⊆ D) : accept D ≤ accept O := by
  apply avg_mono
  intro π
  apply bit_mono
  exact fun hg => ⟨fun p hp => hg.1 p (h hp), fun p hp q hq => hg.2 p (h hp) q (h hq)⟩

private lemma loss_high (O D : Pairs m) (π : Shuffle m) :
    bit (Good O π) - bit (Good D π) ≤ loops (D \ O) π + doubles (D \ O) D π := by
  have hl := loops_nonneg (D \ O) π
  have hd := doubles_nonneg (D \ O) D π
  by_cases h : Good O π
  · rw [bit_yes h]
    by_cases h' : Good D π
    · rw [bit_yes h', sub_self]; exact add_nonneg hl hd
    rw [bit_no h', sub_zero]
    have hh {p q : Pair m} (hp : p ∈ D \ O) (hq : q ∈ D) (hpq : Double π p q) :
        1 ≤ doubles (D \ O) D π := by
      have h₁ := single_le_sum (f := fun r : Pair m × Pair m => bit (Double π r.1 r.2))
        (fun _ _ => bit_nonneg _) (show (p,q) ∈ (D \ O) ×ˢ D from mem_product.mpr ⟨hp,hq⟩)
      rw [bit_yes hpq] at h₁
      exact h₁
    unfold Good at h'
    push Not at h'
    by_cases he : ∀ p ∈ D, mate π p.1 ≠ p.2
    · obtain ⟨p,hp,q,hq,hpq⟩ := h' he
      refine le_add_of_nonneg_of_le hl ?_
      by_cases hp' : p ∈ O
      · exact hh (mem_sdiff.mpr ⟨hq, fun hq' => h.2 p hp' q hq' hpq⟩) hp (reverse_double hpq)
      exact hh (mem_sdiff.mpr ⟨hp,hp'⟩) hq hpq
    push Not at he
    obtain ⟨p,hp,hp'⟩ := he
    have hpO : p ∈ D \ O := mem_sdiff.mpr ⟨hp, fun h' => h.1 p h' hp'⟩
    have h₁ := single_le_sum (f := fun q : Pair m => bit (mate π q.1 = q.2))
      (fun _ _ => bit_nonneg _) hpO
    rw [bit_yes hp'] at h₁
    exact le_add_of_le_of_nonneg h₁ hd
  rw [bit_no h, zero_sub]
  exact le_trans (neg_nonpos.mpr (bit_nonneg _)) (add_nonneg hl hd)

private lemma scale_bounds {N R T : ℝ} (hN : 64 ≤ N) (hR : 0 ≤ R) (hR' : R ≤ N)
    (hT' : T ≤ N + R) :
    R * (1 / (N - 1)) + R * T * (1 / (N - 1) / (N - 3)) ≤ 10 * R / N := by
  have hn : 0 < N := by linarith
  have h₁ : 0 < N - 1 := by linarith
  have h₃ : 0 < N - 3 := by linarith
  have h₁' : 1 / (N - 1) ≤ 2 / N := by
    rw [div_le_div_iff₀ h₁ hn]
    linarith
  have h₃' : 1 / (N - 3) ≤ 2 / N := by
    rw [div_le_div_iff₀ h₃ hn]
    linarith
  have h : 1 / (N - 1) / (N - 3) ≤ 2/N * (2/N) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul h₁' h₃' (by positivity) (by positivity)
  have ht : R * T ≤ R * (2*N) :=
    mul_le_mul_of_nonneg_left (by linarith only [hR',hT']) hR
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁' hR)
    (mul_le_mul ht h (by positivity) (by positivity))).trans_eq ?_
  field_simp
  ring

/-- Extra conflicts outside the shared block cost at most a constant times their density. -/
lemma accept_loss {O D : Pairs m} (h : O ⊆ D) (hD : Valid D) (hN : 64 ≤ slots m)
    (hc : (O.card : ℝ) ≤ slots m) :
    accept O - accept D ≤ 10 * ((D \ O).card : ℝ) / slots m := by
  let R := D \ O
  have hn : 0 < slots m := by linarith
  by_cases hr : (R.card : ℝ) ≤ slots m
  · have h' := avg_mono (loss_high O D)
    rw [avg_sub, avg_add] at h'
    have hcard : (D.card : ℝ) ≤ slots m + R.card := by
      have : D.card = O.card + R.card := by
        unfold R
        rw [card_sdiff_of_subset h, Nat.add_sub_of_le (card_le_card h)]
      rw [this, Nat.cast_add]
      exact add_le_add_left hc _
    have hd : ∀ p ∈ R, p.1 ≠ p.2 := fun p hp => (hD p (mem_sdiff.mp hp).1).1
    exact h'.trans ((add_le_add (loops_bound hN R) (doubles_bound hN hd D)).trans
      (scale_bounds hN (by positivity) hr hcard))
  refine le_trans (sub_le_self _ (accept_nonneg D)) ((accept_one O).trans ?_)
  rw [le_div_iff₀ hn, one_mul]
  change slots m ≤ 10 * (R.card : ℝ)
  linarith

end

end CliqueSubdivisions.Simplicity
