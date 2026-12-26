module

public import PositiveDiameter.Completion

public section

open Finset
open scoped Classical

namespace PositiveDiameter

variable {V W : Type*} {G : V → V → Prop} {H : W → W → Prop} {π : V → W} {n d : ℕ}

private noncomputable def closed (G : V → V → Prop) (x y : V) :=
  if x = y ∨ G x y then 1 else (0 : ℕ)

private lemma project_closed (hp : Projection G H π) (x y : V) :
    closed G x y = closed H (π x) (π y) := by
  by_cases he : x = y
  · simp [closed, he]
  · simp [closed, hp.2.1, he]

private lemma upper_add (m k : ℕ) (hn : 3 ≤ n) (hm : n < m) :
    upper (m+k) n + (m+k) + (n-2)*k =
      upper m n + m + 2*m*k + k*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc m k 1, Nat.mul_add (n-2), Nat.mul_one]
    have hs := upper_step (n := n) (m := m+k) (by omega) hn
    have hr : 2*m*(k+1) + (k+1)*(k+1) = 2*m*k + k*k + 2*(m+k)+1 := by ring
    omega

variable [Fintype V] [Fintype W]

private lemma closed_total (hl : Loopless G) :
    (∑ x, ∑ y, closed G x y) = size G + Fintype.card V := by
  have ht : ∀ x y, closed G x y =
      (if G x y then 1 else 0) + (if x = y then 1 else 0) := by
    intro x y
    by_cases h : x = y
    · simp [closed, h, hl y]
    · simp [closed, h]
  simp only [ht, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← card_eq_sum_ones,
    card_univ, size_sum]

private lemma expansion_size (hn : 3 ≤ n) (hl : Loopless G) (hh : Loopless H)
    (hm : n < Fintype.card W) (h : Exact H n) (hd : size H + d = upper (Fintype.card W) n)
    (hp : Projection G H π)
    (hc : ∀ x y, x ≠ y → π x = π y → d + 2 ≤ (block H (π x)).card) :
    size G + d = upper (Fintype.card V) n := by
  obtain ⟨P, hf⟩ := profile_exists (by omega) hh h
  have he := deficit hn hm hf
  obtain ⟨σ, hσ⟩ := Function.surjective_iff_hasRightInverse.mp hp.1
  let S := univ.image σ
  let R := Sᶜ
  have hsize : Fintype.card W + R.card = Fintype.card V := by
    have ht := S.card_compl_add_card
    have hz : S.card = Fintype.card W := (card_image_of_injective _ hσ.injective).trans card_univ
    unfold R
    omega
  have large : ∀ v ∈ R, (P.holes H).card + P.gaps.card + 2 ≤ (block H (π v)).card := by
    intro v hv
    have hv' : v ≠ σ (π v) := by
      intro e
      exact (mem_compl.mp hv) (mem_image.mpr ⟨_, mem_univ _, e.symm⟩)
    have hc' := hc v _ hv' (hσ _).symm
    omega
  have rr : ∀ v ∈ R, ∀ w ∈ R, closed G v w = 1 := by
    intro v hv w hw
    have hv' := large v hv
    have hw' := large w hw
    have hpw := (close_blocks hn hf hv' hw').2
    obtain ⟨_, hcv, _⟩ := large_block hn hf (x := π v) (by omega)
    obtain ⟨hiw, _, _⟩ := large_block hn hf (x := π w) (by omega)
    have he' : π v = π w ∨ H (π v) (π w) := by
      apply or_iff_not_imp_left.mpr
      exact fun hne => hcv.1 _ ⟨hne, (P.internal hiw).2.2.le.trans hpw⟩
    rw [project_closed hp]; exact ite_eq_left he'
  have sr : ∀ v ∈ R,
      (∑ w ∈ S, closed G v w) + (∑ w ∈ S, closed G w v) + (n-2) = 2 * Fintype.card W := by
    intro v hv
    unfold S
    rw [sum_image hσ.injective.injOn, sum_image hσ.injective.injOn]
    simp_rw [project_closed hp, hσ _]
    exact level_degree hn hf (large v hv)
  have ss : (∑ v ∈ S, ∑ w ∈ S, closed G v w) = size H + Fintype.card W := by
    unfold S
    simp_rw [sum_image hσ.injective.injOn, project_closed hp, hσ _]
    exact closed_total hh
  have hrr : (∑ v ∈ R, ∑ w ∈ R, closed G v w) = R.card * R.card :=
    sum_const_nat fun v hv => by
      simpa using sum_const_nat (s := R) (f := closed G v) (m := 1) (rr v hv)
  have hsr := sum_const_nat (s := R) (m := 2 * Fintype.card W)
    (f := fun v => (∑ w ∈ S, closed G v w) + (∑ w ∈ S, closed G w v) + (n-2)) sr
  rw [sum_add_distrib, sum_add_distrib, sum_const_nat (s := R) (m := n-2) (f := fun _ => n-2) (fun _ _ => rfl), Nat.mul_comm R.card (n-2),
    Nat.mul_comm R.card (2 * _)] at hsr
  have ht := closed_total hl
  rw [← sum_add_sum_compl S] at ht
  have hc' : ∀ v, ∑ w, closed G v w =
      (∑ w ∈ S, closed G v w) + (∑ w ∈ R, closed G v w) :=
    fun v => (sum_add_sum_compl S _).symm
  simp_rw [hc'] at ht
  rw [sum_add_distrib, sum_add_distrib, ss, sum_comm (s := S) (t := R)] at ht
  have hu := upper_add _ R.card hn hm
  rw [hsize] at hu
  unfold R at hrr hsr hu ht
  omega

lemma strict_fiber (hp : Projection G H π) {x y : V} (hne : x ≠ y) (he : π x = π y) :
    (block H (π x)).card < (block G x).card := by
  have hm : y ∈ block G x := mem_block.mpr ((twin_projection hp).mpr
    (he ▸ Twins.refl H (π x)))
  have hs : block H (π x) ⊆ ((block G x).erase y).image π := by
    intro u hu
    obtain ⟨v, rfl⟩ := hp.1 u
    by_cases hv : v = y
    · exact mem_image.mpr ⟨x, mem_erase.mpr ⟨hne, mem_block.mpr (Twins.refl _ _)⟩, hv ▸ he⟩
    · exact mem_image.mpr ⟨v, mem_erase.mpr ⟨hv, mem_block.mpr
        ((twin_projection hp).mpr (mem_block.mp hu))⟩, rfl⟩
  exact lt_of_le_of_lt ((card_le_card hs).trans card_image_le) (card_erase_lt_of_mem hm)

theorem expansion (hn : 3 ≤ n) (hl : Loopless G) (hh : Loopless H)
    (hm : n < Fintype.card W) (h : Exact H n) (hd : size H + d = upper (Fintype.card W) n)
    (hp : Projection G H π)
    (hc : ∀ x y, x ≠ y → π x = π y → d + 2 ≤ (block H (π x)).card) :
    Exact G n ∧ size G + d = upper (Fintype.card V) n :=
  ⟨(exact_projection hn hh hp).mpr h, expansion_size hn hl hh hm h hd hp hc⟩

universe u

theorem classification {V : Type u} [Fintype V] {G : V → V → Prop} (hn : 3 ≤ n)
    (hm : n < Fintype.card V) (hl : Loopless G) :
    Exact G n ∧ size G + d = upper (Fintype.card V) n ↔
    ∃ (W : Type u) (_ : Fintype W) (H : W → W → Prop) (π : V → W),
      Projection G H π ∧ Loopless H ∧ Exact H n ∧
      n < Fintype.card W ∧ Fintype.card W ≤ n + 4*d + 3 ∧
      size H + d = upper (Fintype.card W) n ∧
      ∀ v, (block H (π v)).card = min (d + 2) (block G v).card := by
  constructor
  · exact fun h => capped_projection hn hm hl h.1 h.2
  · rintro ⟨W, i, H, π, hp, hh, h, hm', _, hd, hc⟩
    apply expansion hn hl hh hm' h hd hp
    intro x y hne he
    have ht := strict_fiber hp hne he
    have hv := hc x
    omega

end PositiveDiameter
