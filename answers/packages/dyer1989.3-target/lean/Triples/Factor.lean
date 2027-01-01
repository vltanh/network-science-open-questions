module

public import Triples.Defs
public import Mathlib.Data.Fintype.Perm

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Triples

variable {I D : Type} {x y z : D → ℤ} {f : I → ℤ} {q t : ℤ}

lemma shellBounds (ht : 0 ≤ t) (h : Separated f q t x y z) (u : Item I D) :
    3*q < shell f q x y z u ∧ shell f q x y z u < 6*q := by
  obtain ⟨hq, hx, hy, hz, hf⟩ := h
  rcases u with i | i | i | i <;> simp only [shell]
  · have := hf i
    omega
  · have := hx i
    omega
  · have := hy i
    omega
  · have := hz i
    omega

private lemma lowEntry (h : Separated f q t x y z) (u : Item I D)
    (hu : shell f q x y z u < 3*q + 8*t) :
    (∃ i, u = first i) ∨ (∃ i, u = second i) := by
  obtain ⟨hq, _, _, hz, hf⟩ := h
  rcases u with i | i | i | i <;> simp only [shell] at hu
  · have := hf i
    omega
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨i, rfl⟩
  · have := hz i
    omega

/-- A target triple through a high entry uses exactly the indicated low types. See `lem:separation`. -/
theorem separation (I D : Type) (f : I → ℤ) (q t : ℤ) (x y z : D → ℤ)
    (h : Separated f q t x y z) (i : D) (v w : Item I D) :
    shell f q x y z (third i) + shell f q x y z v + shell f q x y z w = 12*q ↔
      ∃ j k, x j + y k = z i ∧
        ((v = first j ∧ w = second k) ∨ (w = first j ∧ v = second k)) := by
  constructor
  · intro he
    have hz := h.2.2.2.1 i
    have hv := (shellBounds (by omega) h v).1
    have hw := (shellBounds (by omega) h w).1
    change 6*q - (8*z i + 3) + shell f q x y z v + shell f q x y z w = 12*q at he
    have hv' := lowEntry h v (by omega)
    have hw' := lowEntry h w (by omega)
    rcases hv' with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> rcases hw' with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
      simp only [shell] at he <;> try omega
    · exact ⟨j, k, by omega, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨k, j, by omega, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨j, k, he, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;>
      simp only [shell] <;> omega

private def owner (p r : Equiv.Perm D) : D ⊕ D ⊕ D → D
  | .inl i => p.symm i
  | .inr (.inl i) => r.symm i
  | .inr (.inr i) => i

private def glue (p r : Equiv.Perm D) (R : I → I → Prop) :
    Item I D → Item I D → Prop
  | .inl i, .inl j => R i j
  | .inr i, .inr j => owner p r i = owner p r j
  | _, _ => False

private lemma glueRow (p r : Equiv.Perm D) (R : I → I → Prop) (i : D) (u : Item I D) :
    glue p r R (third i) u ↔
      u = third i ∨ u = first (p i) ∨ u = second (r i) := by
  rcases u with j | j | j | j <;>
    simp [glue, owner, first, second, third, Equiv.eq_symm_apply, eq_comm]

/-- A high index determines the roles and the equation of its companions. -/
def HighRule (v : Item I D → ℤ) (T : ℤ) (x y z : D → ℤ) :=
  ∀ i u w, v (third i) + v u + v w = T ↔
    ∃ j k, x j + y k = z i ∧
      ((u = first j ∧ w = second k) ∨ (w = first j ∧ u = second k))

variable {v : Item I D → ℤ} {T : ℤ}

private lemma glueSol (hv : HighRule v T x y z) (p r : Equiv.Perm D) (R : I → I → Prop)
    (hmatch : ∀ i, x (p i) + y (r i) = z i) (hR : Solution (fun i => v (base i)) T R) :
    Solution v T (glue p r R) := by
  have hit (i : D) : v (third i) + v (first (p i)) + v (second (r i)) = T :=
    (hv _ _ _).mpr ⟨_, _, hmatch i, Or.inl ⟨rfl, rfl⟩⟩
  constructor
  · rintro (i | i) (j | j) hij
    · funext u
      cases u <;> simp only [glue, hR.1 i j hij]
    · exact False.elim hij
    · exact False.elim hij
    · change owner p r i = owner p r j at hij
      funext u
      cases u <;> simp only [glue, hij]
  · rintro (i | i | i | i)
    · obtain ⟨j, k, hij, hik, hjk, he, hr⟩ := hR.2 i
      refine ⟨base j, base k, ?_, ?_, ?_, he, ?_⟩
      · simpa [base] using hij
      · simpa [base] using hik
      · simpa [base] using hjk
      · rintro (u | u) <;> simp [glue, base, hr]
    · obtain ⟨j, rfl⟩ := p.surjective i
      refine ⟨second (r j), third j, by simp, by simp, by simp, ?_, ?_⟩
      · change v (first (p j)) + v (second (r j)) + v (third j) = T
        linarith [hit j]
      · rintro (u | u | u | u) <;>
          simp [glue, owner, second, third, Equiv.eq_symm_apply, eq_comm]
    · obtain ⟨j, rfl⟩ := r.surjective i
      refine ⟨first (p j), third j, by simp, by simp, by simp, ?_, ?_⟩
      · change v (second (r j)) + v (first (p j)) + v (third j) = T
        linarith [hit j]
      · rintro (u | u | u | u) <;>
          simp [glue, owner, first, third, Equiv.eq_symm_apply, eq_comm]
    · refine ⟨first (p i), second (r i), by simp, by simp, by simp, ?_, glueRow p r R i⟩
      exact hit i

private def assemble (hv : HighRule v T x y z)
    (a : Pairings x y z × Parts (fun i => v (base i)) T) : Parts v T :=
  ⟨glue a.1.val.1 a.1.val.2 a.2.val, glueSol hv _ _ _ a.1.property a.2.property⟩

private lemma assembleInj (h : HighRule v T x y z) : Function.Injective (assemble h) := by
  rintro ⟨⟨⟨p, r⟩, hw⟩, ⟨R, hR⟩⟩ ⟨⟨⟨p', r'⟩, hw'⟩, ⟨R', hR'⟩⟩ h
  have he : glue p r R = glue p' r' R' := congrArg Subtype.val h
  refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) (Subtype.ext (congrArg restrictToInput he))
  · apply Equiv.ext
    intro i
    have h₁ := (glueRow p r R i (first (p i))).2 (Or.inr (Or.inl rfl))
    rw [he, glueRow] at h₁
    simpa [first, second, third] using h₁
  · apply Equiv.ext
    intro i
    have h₁ := (glueRow p r R i (second (r i))).2 (Or.inr (Or.inr rfl))
    rw [he, glueRow] at h₁
    simpa [first, second, third] using h₁

private lemma readBoundary [Fintype D] (h : HighRule v T x y z)
    (S : Item I D → Item I D → Prop) (hs : Solution v T S) :
    ∃ p r : Equiv.Perm D, (∀ i, x (p i) + y (r i) = z i) ∧
      S = glue p r (restrictToInput S) := by
  have rows (i : D) :
      ∃ a b, x a + y b = z i ∧ ∀ u,
        S (third i) u ↔ u = third i ∨ u = first a ∨ u = second b := by
    obtain ⟨u, w, _, _, _, he, hr⟩ := hs.2 (third i)
    obtain ⟨a, b, hab, hd⟩ := (h i u w).1 he
    refine ⟨a, b, hab, fun u => ?_⟩
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hr u
    · rw [hr, @or_comm (u = second b) (u = first a)]
  choose a b hm hr using rows
  have unique (i j : D) (u : Item I D) (hi : S (third i) u) (hj : S (third j) u) :
      i = j := by
    have hrow : S (third i) = S (third j) :=
      (hs.1 _ _ hi).symm.trans (hs.1 _ _ hj)
    have hg : S (third j) (third i) := by rw [← hrow, hr]; exact Or.inl rfl
    simpa [hr, first, second, third] using hg
  have injA : Function.Injective a := by
    intro i j he
    exact unique i j (first (a i)) ((hr _ _).2 (Or.inr (Or.inl rfl)))
      ((hr _ _).2 (Or.inr (Or.inl (congrArg first he))))
  have injB : Function.Injective b := by
    intro i j he
    exact unique i j (second (b i)) ((hr _ _).2 (Or.inr (Or.inr rfl)))
      ((hr _ _).2 (Or.inr (Or.inr (congrArg second he))))
  let p := Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card a).2 ⟨injA, rfl⟩)
  let r := Equiv.ofBijective b ((Fintype.bijective_iff_injective_and_card b).2 ⟨injB, rfl⟩)
  let R := restrictToInput S
  have high (i : D) : S (third i) = glue p r R (third i) := by
    funext u
    exact propext ((hr i u).trans (glueRow p r R i u).symm)
  have allRows (j : D ⊕ D ⊕ D) : S (.inr j) = glue p r R (.inr j) := by
    have hown : S (third (owner p r j)) (.inr j) := by rw [high]; exact Eq.refl _
    rw [hs.1 _ _ hown, high]
    funext u
    cases u <;> rfl
  refine ⟨p, r, hm, ?_⟩
  funext u v
  rcases u with i | j
  · rcases v with k | l
    · rfl
    · apply propext
      refine iff_of_false (fun he => ?_) id
      have hrel : S (.inr l) (.inl i) := by
        rw [hs.1 _ _ he]
        obtain ⟨_, _, _, _, _, _, hh⟩ := hs.2 (.inl i)
        exact (hh _).2 (Or.inl rfl)
      rw [allRows] at hrel
      exact hrel
  · exact congrFun (allRows j) v

private lemma middleSolution (p r : Equiv.Perm D) (R : I → I → Prop)
    (hs : Solution v T (glue p r R)) :
    Solution (fun i => v (base i)) T R := by
  constructor
  · intro i j he
    funext u
    exact congrFun (hs.1 (base i) (base j) he) (base u)
  · intro i
    obtain ⟨u, v, hiu, hiv, huv, he, hr⟩ := hs.2 (base i)
    have hu := (hr u).2 (Or.inr (Or.inl rfl))
    have hv := (hr v).2 (Or.inr (Or.inr rfl))
    rcases u with j | j
    · rcases v with k | k
      · refine ⟨j, k, ?_, ?_, ?_, he, fun w => ?_⟩
        · exact fun h => hiu (congrArg Sum.inl h)
        · exact fun h => hiv (congrArg Sum.inl h)
        · exact fun h => huv (congrArg Sum.inl h)
        · simpa [base, glue] using hr (base w)
      · exact False.elim hv
    · exact False.elim hu

private lemma assembleSurj [Fintype D] (h : HighRule v T x y z) :
    Function.Surjective (assemble h) := by
  rintro ⟨S, hs⟩
  obtain ⟨p, r, hm, he⟩ := readBoundary h S hs
  have hR : Solution (fun i => v (base i)) T (restrictToInput S) := by
    rw [he] at hs
    exact middleSolution p r _ hs
  exact ⟨(⟨(p, r), hm⟩, ⟨_, hR⟩), Subtype.ext he.symm⟩

lemma factorByRule [Fintype D] (h : HighRule v T x y z) :
    Nonempty (Parts v T ≃ Pairings x y z × Parts (fun i => v (base i)) T) :=
  ⟨(Equiv.ofBijective (assemble h) ⟨assembleInj h, assembleSurj h⟩).symm⟩

/-- A partition splits into a boundary matching and a middle partition. See `thm:factor`. -/
theorem factor (I D : Type) [Fintype I] [Fintype D] (f : I → ℤ) (q t : ℤ)
    (x y z : D → ℤ) (h : Separated f q t x y z) :
    Nonempty (Parts (shell f q x y z) (12*q) ≃ Pairings x y z × Parts f (12*q)) ∧
    Nat.card (Parts (shell f q x y z) (12*q)) =
      Nat.card (Pairings x y z) * Nat.card (Parts f (12*q)) := by
  obtain ⟨e⟩ := factorByRule (v := shell f q x y z) (x := x) (y := y) (z := z)
    (T := 12*q) (separation I D f q t x y z h)
  exact ⟨⟨e⟩, (Nat.card_congr e).trans (Nat.card_prod _ _)⟩

end Triples
