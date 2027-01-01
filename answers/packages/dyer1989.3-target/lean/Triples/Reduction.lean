module

public import Triples.Range
public import Triples.Factor

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Triples

variable {I D : Type}

private def retarget (a b : I → ℤ) (A B : ℤ)
    (h : ∀ i j k, a i + a j + a k = A ↔ b i + b j + b k = B) :
    Parts a A ≃ Parts b B :=
  Equiv.subtypeEquivRight fun _ => by simp only [Solution, h]

private abbrev emptyPart (a : Empty → ℤ) (B : ℤ) : Unique (Parts a B) where
  default := ⟨fun _ _ => False, fun i => i.elim, fun i => i.elim⟩
  uniq := fun _ => Subtype.ext (funext fun i => i.elim)

private lemma tagRule {r : ℕ} (a b c : Fin r → ℤ) (t : ℕ) :
    HighRule (tagged a b c) (8*t) a b (fun i => (t : ℤ) - c i) := by
  intro i u v
  dsimp only
  constructor
  · intro he
    rcases u with j | j | j | j <;> rcases v with k | k | k | k <;> try contradiction
    all_goals simp only [tagged] at he; try omega
    · exact ⟨j, k, by omega, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨k, j, by omega, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨j, k, he, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> simp only [tagged] <;> omega

/-- Distinct role tags preserve the numerical matching solutions. See `lem:tags`. -/
theorem tags (r t : ℕ) (a b c : Fin r → ℤ) (h : Source a b c t) :
    let A := tagged a b c
    let B := 8*(t : ℤ)
    Function.Injective A ∧ (∀ i, 0 ≤ A i ∧ A i ≤ B) ∧
    Fintype.card (Item Empty (Fin r)) = 3*r ∧ (∑ i, A i) = (r : ℤ)*B ∧
    Nonempty (Parts A B ≃ Pairings a b (fun i => (t : ℤ) - c i)) := by
  obtain ⟨_, hi, hb, hs⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | i | i | i) (j | j | j | j) e <;> try contradiction
    all_goals simp only [tagged] at e; try omega
    · have he := hi (a₁ := .inl i) (a₂ := .inl j) (by change a i = a j; omega)
      rw [Sum.inl.inj he]
    · have he := hi (a₁ := .inr (.inl i)) (a₂ := .inr (.inl j)) (by change b i = b j; omega)
      rw [Sum.inl.inj (Sum.inr.inj he)]
    · have he := hi (a₁ := .inr (.inr i)) (a₂ := .inr (.inr j)) (by change c i = c j; omega)
      rw [Sum.inr.inj (Sum.inr.inj he)]
  · rintro (i | i | i | i)
    · exact i.elim
    all_goals have := hb i; simp only [tagged]; omega
  · simp [Item]
    omega
  · simp only [Fintype.sum_sum_type, tagged, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_of_isEmpty]
    linarith
  · obtain ⟨e⟩ := factorByRule (tagRule a b c t)
    let _ := emptyPart (fun i => tagged a b c (base i)) (8*t)
    exact ⟨e.trans (Equiv.prodUnique _ _)⟩

private lemma repetitionRule (a : I → ℤ) (B T : ℤ) :
    HighRule (value a B T (fun _ : D => 0)) (3*T)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  intro i u v
  constructor
  · intro he
    rcases u with j | j | j | j <;> rcases v with k | k | k | k <;>
      simp only [value] at he <;> try omega
    · exact ⟨j, k, by simp, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨k, j, by simp, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨j, k, _, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> simp only [value] <;> omega

/-- Constant padding coordinates give independent permutations of the added roles. See `thm:multiplicity`. -/
theorem multiplicity (I D : Type) [Fintype I] [Fintype D] (a : I → ℤ) (B T : ℤ) :
    let A := value a B T (fun _ : D => 0)
    Nonempty (Parts A (3*T) ≃ (Equiv.Perm D × Equiv.Perm D) × Parts a B) ∧
    Nat.card (Parts A (3*T)) = (Fintype.card D).factorial ^ 2 * Nat.card (Parts a B) := by
  obtain ⟨e⟩ := factorByRule (repetitionRule (D := D) a B T)
  let ef := retarget (fun i => value a B T (fun _ : D => 0) (base i)) a (3*T) B
    (by intro i j k; simp only [value]; omega)
  let ep : Pairings (fun _ : D => 0) (fun _ => 0) (fun _ => 0) ≃
      Equiv.Perm D × Equiv.Perm D := Equiv.subtypeUnivEquiv fun _ _ => by simp
  let e' := e.trans (Equiv.prodCongr ep ef)
  refine ⟨⟨e'⟩, ?_⟩
  rw [Nat.card_congr e', Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Equiv.Perm D),
    Fintype.card_perm, sq]

/-- The target 84m construction is a bijection from numerical matchings. See `thm:parsimonious`. -/
theorem parsimonious (r t : ℕ) (a b c : Fin r → ℤ) (h : Source a b c t) :
    let p := 16*t+84
    let m := r+p
    let A := value (tagged a b c) (8*t) (28*m) (coord p)
    84*m ≤ m^2 ∧ ValidList A m (84*m) ∧
      Nonempty (Parts A (84*m) ≃ Pairings a b (fun i => (t : ℤ) - c i)) := by
  let p := 16*t+84
  let m := r+p
  let g := tagged a b c
  let B := 8*(t : ℤ)
  let T := 28*(m : ℤ)
  obtain ⟨hi, hb, hc, hs, ⟨e⟩⟩ := tags r t a b c h
  have hr := h.1
  have hp : 2*B ≤ (p : ℤ) := by unfold B p; omega
  obtain ⟨hcoord, hval, hbounds⟩ := linear _ g B r p hr hp hb hi
  obtain ⟨hn, ht⟩ := total _ _ g B T (coord p) r hc hs
  have he : Set.BijOn (extend (D := Fin p)) {R | Solution g B R}
      {S | Solution (value g B T (coord p)) (3*T) S} :=
    bijection _ _ g B T _ hcoord
  have hsize : 84 ≤ m := by unfold m p; omega
  have hscale : 3*T = 84*(m : ℤ) := by unfold T; ring
  have hbase : 28*((r : ℤ)+p) = T := by simp [T, m]
  rw [hbase] at hval hbounds
  rw [Fintype.card_fin] at hn ht
  rw [← Nat.cast_add, hscale] at ht
  refine ⟨?_, ⟨hn, hval, ?_, ht⟩, ?_⟩
  · exact (Nat.mul_le_mul_right m hsize).trans_eq (sq m).symm
  · intro i
    have h' := hbounds i
    change 84*(m : ℤ) < 4*value g B T (coord p) i ∧ 2*value g B T (coord p) i < 84*m
    unfold m
    omega
  · change Nonempty (Parts (value g B T (coord p)) (84*m) ≃ _)
    rw [← hscale]
    exact ⟨(Set.BijOn.equiv _ he).symm.trans e⟩

/-- The repeated instance has a prescribed power of the target as its block count. See `thm:repeatedSource`. -/
theorem repeatedSource (r t h : ℕ) (a b c : Fin r → ℤ) (hs : Source a b c t) (hh : 1 ≤ h) :
    let T := 84*(r+32*t)
    let p := T^h-r
    let A := value (fun i => tagged a b c i + 8*t) (32*t) (28*(r+32*t)) (fun _ : Fin p => 0)
    let M := Pairings a b (fun i => (t : ℤ) - c i)
    Fintype.card (Item (Item Empty (Fin r)) (Fin p)) = 3*T^h ∧
      (∀ i, (T : ℤ) < 4*A i ∧ 2*A i < T) ∧ (∑ i, A i) = ((T^h : ℕ) : ℤ)*T ∧
      Nat.card (Parts A T) = p.factorial ^ 2 * Nat.card M ∧
      (Nonempty (Parts A T) ↔ Nonempty M) := by
  let T := 84*(r+32*t)
  let p := T^h-r
  let g := tagged a b c
  let z := fun _ : Fin p => (0 : ℤ)
  let b₀ := 8*(t : ℤ)
  let u := fun i => g i + b₀
  let B := 32*(t : ℤ)
  let K := 28*((r : ℤ)+32*t)
  let A := value u B K z
  let M := Pairings a b (fun i => (t : ℤ) - c i)
  obtain ⟨_, hb, hc, hs', ⟨e⟩⟩ := tags r t a b c hs
  have hu (i) : 0 ≤ u i ∧ 2*u i ≤ B := by
    have := hb i
    unfold u g b₀ B
    omega
  have ht : 3*K = (T : ℤ) := by simp [K, T]; ring
  have hsum : ∑ i, u i = (r : ℤ)*B := by
    simp only [u, g, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hc, hs', B, b₀]
    push_cast
    ring
  have hpow := Nat.le_self_pow (show h ≠ 0 by omega) T
  have hm : r+p = T^h := by
    have hr : r ≤ T := by unfold T; omega
    unfold p
    omega
  obtain ⟨hcard, htotal⟩ := total _ _ u B K z r hc hsum
  rw [Fintype.card_fin, hm] at hcard
  rw [Fintype.card_fin, ← Nat.cast_add, hm, ht] at htotal
  obtain ⟨hinterval, hsol⟩ := repetition _ (Fin p) u B r (by have := hs.1; omega)
    (by unfold B; omega) hu
  have hK : 28*((r : ℤ)+B) = K := rfl
  have hT : 84*((r : ℤ)+B) = (T : ℤ) := by unfold T B; push_cast; rfl
  rw [hK] at hinterval
  rw [hK, hT] at hsol
  let e' : Parts u B ≃ M :=
    (retarget u g B b₀ (by intro i j k; unfold u B b₀; omega)).trans e
  have hmul := (multiplicity _ (Fin p) u B K).2
  rw [ht, Fintype.card_fin, Nat.card_congr e'] at hmul
  refine ⟨hcard, ?_, htotal, hmul, ?_⟩
  · intro i
    have := hinterval i
    change (T : ℤ) < 4*A i ∧ 2*A i < T
    unfold A z
    omega
  · change Nonempty (Parts A T) ↔ Nonempty M
    rw [← e'.nonempty_congr]
    simpa only [Parts, nonempty_subtype, A, z] using hsol

end Triples
