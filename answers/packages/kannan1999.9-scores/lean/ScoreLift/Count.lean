module

public import ScoreLift.Scores

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ScoreLift


open scoped BigOperators

private lemma transitive (m : ℕ) : Tournament (orderWins m) := by
  constructor
  · simp [orderWins]
  · intro i j ne
    rcases lt_or_gt_of_ne ne with h|h <;> simp [orderWins,h,h.not_gt]

/-- Independent rotations reduce the count to a table count and two tournament factors. See `thm:factor`. -/
theorem factor {m l p : ℕ} [NeZero p] [Fact p.Prime] (r : Fin m → ℕ) (c : Fin l → ℕ)
    (hp : m < p) (odd : Odd p) (bounds : ∀ j, c j ≤ m) :
    Nat.card (Fiber (query p r c)) ≡ Nat.card (Tables r c) *
      Nat.card (Fiber (regular l)) * (2^half p)^l [MOD p] := by
  have size : Nat.card (Fin l → Fin p) = p^l := by rw [Nat.card_fun,Nat.card_fin,Nat.card_fin]
  have ort := orbit size (query p r c) (rotate m)
    (by rintro (i|⟨j,a⟩) <;> simp [rotate])
    (by rintro g h (i|⟨j,a⟩) <;> simp [rotate,add_assoc])
    (by rintro g (i|⟨j,a⟩) <;> rfl)
  let Data := (Tables r c × Fiber (regular l)) × (Fin l → Cyclic p)
  let make (x : Data) : Fixed (query p r c) (rotate m) := by
    let X := x.1.1
    let C := x.1.2
    have prop := blocks (orderWins m) C.val X.val x.2 (transitive m) C.property.1
    have h := (scores (orderWins m) C.val X.val x.2 (transitive m) C.property.1
      r c hp bounds).mpr ⟨rfl,C.property.2,X.property⟩
    exact ⟨⟨_,prop.1,h⟩,prop.2⟩
  have bij : Function.Bijective make := by
    constructor
    · rintro ⟨⟨X,C⟩,D⟩ ⟨⟨Y,H⟩,E⟩ eq
      have same : build (orderWins m) C.val X.val D = build (orderWins m) H.val Y.val E :=
        congrArg (fun t => t.val.val) eq
      have xy : X = Y := by
        apply Subtype.ext
        funext i j
        exact congrFun (congrFun same (.inl i)) (.inr (j,0))
      have ch : C = H := by
        apply Subtype.ext
        funext j u
        by_cases h : j = u
        · subst u
          rw [C.property.1.1,H.property.1.1]
        simpa [build,h] using congrFun (congrFun same (.inr (j,0))) (.inr (u,0))
      have de : D = E := by
        funext j
        apply Subtype.ext
        funext d
        simpa [build] using congrFun (congrFun same (.inr (j,0))) (.inr (j,d))
      rw [xy,ch,de]
    · intro F
      obtain ⟨R,C,X,D,hr,hc,hF⟩ := shape F.val.val F.val.property.1 F.property
      have h := F.val.property.2
      rw [hF] at h
      obtain ⟨eq,cs,rs,xs⟩ := (scores R C X D hr hc r c hp bounds).mp h
      subst R
      exact ⟨⟨⟨⟨X,rs,xs⟩,⟨C,hc,cs⟩⟩,D⟩,Subtype.ext (Subtype.ext hF.symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective make bij)] at ort
  unfold Data at ort
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun,Nat.card_fin,cycleCount odd] at ort
  exact ort

private lemma twice {n : ℕ} (h : Odd n) : 2 * half n + 1 = n := by
  obtain ⟨k,hk⟩ := h
  unfold half
  omega

/-- A prime power number of columns gives a normalized invertible multiple of the table count. See `thm:congruence`. -/
theorem congruence {m l p k : ℕ} [NeZero p] [NeZero l] [Fact p.Prime]
    (r : Fin m → ℕ) (c : Fin l → ℕ) (hp : m < p) (odd : Odd p)
    (bounds : ∀ j, c j ≤ m) (size : l = p^k) :
    Nat.card (Fiber (query p r c)) ≡ 2^half (p*l) * Nat.card (Tables r c) [MOD p] := by
  have ol : Odd l := size.symm ▸ odd.pow
  have h := factor r c hp odd bounds
  have mod := regularCount (p:=p) size ol
  have q := h.trans (((Nat.ModEq.refl _).mul mod).mul (Nat.ModEq.refl _))
  have halves : half (p*l) = half l + half p*l := by
    have eq := congrArg (fun v => v*l) (twice odd)
    linarith [twice ol,twice (odd.mul ol)]
  rw [halves,pow_add,pow_mul]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using q

/-- Almost central row sums imply a uniform bound on deviations from the mean score. See `lem:close`. -/
theorem close {m l p : ℕ} (r : Fin m → ℕ) (c : Fin l → ℕ)
    (hp : m < p) (odd : Odd p) (ol : Odd l)
    (near : ∀ i, r i ≤ half l + p ∧ half l ≤ r i + p) (v : Players m l p) :
    2 * query p r c v + 1 ≤ m + l*p + 4*p^2 ∧
    m + l*p ≤ 2 * query p r c v + 1 + 4*p^2 := by
  have hm := congrArg (fun v => p*v) (twice ol)
  have p2 : p ≤ p^2 := by nlinarith
  rcases v with i | ⟨j,a⟩
  · obtain ⟨lo,hi⟩ := near i
    simp only [query]
    constructor <;> linarith [i.isLt,Nat.mul_le_mul_left p lo,Nat.mul_le_mul_left p hi]
  · simp only [query]
    constructor <;> linarith [twice odd,Nat.sub_le m (c j)]

private lemma combine {s : Finset ℕ} {a b : ℕ}
    (h : ∀ p ∈ s, Nat.Prime p ∧ a ≡ b [MOD p]) : a ≡ b [MOD ∏ p ∈ s, p] := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty];exact Nat.modEq_one
  | @insert p s hp ih =>
    have hp' := h p (mem_insert_self p s)
    have hs := fun q hq => h q (mem_insert_of_mem hq)
    have cp : p.Coprime (∏ i ∈ s, i) := by
      apply Nat.Coprime.symm
      exact Nat.Coprime.prod_left fun q hq =>
        (Nat.coprime_primes (hs q hq).1 hp'.1).mpr (by rintro rfl;contradiction)
    rw [prod_insert hp]
    exact (Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨hp'.2,ih hs⟩

/-- Residues with prime product above the binary table bound determine the count. See `thm:recover`. -/
theorem recover {m l : ℕ} (r : Fin m → ℕ) (c : Fin l → ℕ)
    (primes : Finset ℕ) (valid : ∀ p ∈ primes, Nat.Prime p ∧ 2 < p)
    (big : 2^(m*l) < ∏ p ∈ primes, p) (e : ℕ → ℕ) (y : ℕ)
    (small : y ≤ 2^(m*l))
    (res : ∀ p ∈ primes, 2^(e p) * y ≡ 2^(e p) * Nat.card (Tables r c) [MOD p]) :
    y = Nat.card (Tables r c) := by
  have bound : Nat.card (Tables r c) ≤ 2^(m*l) := by
    have h := Nat.card_le_card_of_injective (fun x : Tables r c => x.val) Subtype.val_injective
    have b : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
    unfold Sheet at h
    rw [Nat.card_fun,Nat.card_fun,b,Nat.card_fin,Nat.card_fin,← pow_mul,mul_comm l m] at h
    exact h
  apply Nat.ModEq.eq_of_lt_of_lt _ (small.trans_lt big) (bound.trans_lt big)
  apply combine
  intro p hp
  have h := valid p hp
  have cop : Nat.Coprime p 2 := h.1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) h.2)
  exact ⟨h.1,Nat.ModEq.cancel_left_of_coprime (cop.pow_right _) (res p hp)⟩

end ScoreLift
