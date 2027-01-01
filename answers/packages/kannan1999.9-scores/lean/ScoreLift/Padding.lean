module

public import ScoreLift.Count
public import ScoreLift.Feasible
import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
open Finset
open scoped Classical BigOperators
noncomputable section
namespace ScoreLift

private lemma constantColumn {m : ℕ} (t : Bool) (f : Fin m → Bool)
    (h : (∑ i, (f i).toNat) = m * t.toNat) (i : Fin m) : f i = t := by
  have hs : (∑ j, (f j).toNat) = ∑ _j : Fin m, t.toNat := by simpa using h
  cases t
  · have bound : ∀ j ∈ univ, false.toNat ≤ (f j).toNat := fun _ _ => Nat.zero_le _
    have e := (sum_eq_sum_iff_of_le bound).mp hs.symm i (mem_univ _)
    cases hi : f i <;> simp_all only [Bool.toNat_true, Bool.toNat_false, Nat.zero_ne_one]
  · have bound : ∀ j ∈ univ, (f j).toNat ≤ true.toNat := by
      intro j _
      cases f j <;> decide
    have e := (sum_eq_sum_iff_of_le bound).mp hs i (mem_univ _)
    cases hi : f i <;> simp_all only [Bool.toNat_true, Bool.toNat_false, Nat.zero_ne_one]

private lemma appendCount {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) (b : ℕ) (t : Bool) :
    Nat.card (Tables (fun i => r i + b * t.toNat)
      (Fin.append c (fun _ : Fin b => m * t.toNat))) = Nat.card (Tables r c) := by
  let extend (X : Sheet m n) : Sheet m (n+b) := fun i => Fin.append (X i) (fun _ => t)
  have rowsExt (X : Sheet m n) (i : Fin m) : rows (extend X) i = rows X i + b * t.toNat := by
    unfold rows
    rw [Fin.sum_univ_add]
    simp [extend]
  let append (X : Tables r c) : Tables (fun i => r i + b * t.toNat)
      (Fin.append c (fun _ : Fin b => m * t.toNat)) := by
    refine ⟨extend X.val, funext fun i => by rw [rowsExt, X.property.1], ?_⟩
    funext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simpa [cols, extend] using congrFun X.property.2 k
    · simp [cols, extend]
  have bij : Function.Bijective append := by
    constructor
    · intro X Y h
      apply Subtype.ext
      funext i j
      have e : extend X.val i (j.castAdd b) = extend Y.val i (j.castAdd b) :=
        congrArg (fun a => a.val i (j.castAdd b)) h
      simpa [extend] using e
    · intro Y
      let X : Sheet m n := fun i j => Y.val i (j.castAdd b)
      have same : extend X = Y.val := by
        funext i j
        refine Fin.addCases (fun k => ?_) (fun k => ?_) j
        · simp [extend, X]
        · rw [show extend X i (Fin.natAdd n k) = t from Fin.append_right ..]
          exact (constantColumn t (fun v => Y.val v (Fin.natAdd n k))
            (by simpa [cols] using congrFun Y.property.2 (Fin.natAdd n k)) i).symm
      have rowEq : rows X = r := by
        funext i
        apply Nat.add_right_cancel (m := b * t.toNat)
        rw [← rowsExt, same, Y.property.1]
      have colEq : cols X = c := by
        funext j
        simpa [cols, X] using congrFun Y.property.2 (j.castAdd b)
      exact ⟨⟨X, rowEq, colEq⟩, Subtype.ext same⟩
  exact (Nat.card_congr (Equiv.ofBijective append bij)).symm

/-- Prescribed full and empty columns extend each table uniquely. See `thm:pad`. -/
theorem padCount {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) (b z : ℕ) :
    Nat.card (Tables (fun i => r i + b)
      (Fin.append (Fin.append c (fun _ : Fin b => m)) (fun _ : Fin z => 0))) =
      Nat.card (Tables r c) := by
  have h := (appendCount (fun i => r i + b * true.toNat)
    (Fin.append c (fun _ : Fin b => m * true.toNat)) z false).trans (appendCount r c b true)
  simpa using h

private theorem twiceHalf {n : ℕ} (odd : Odd n) : 2 * half n + 1 = n := by
  obtain ⟨a, ha⟩ := odd
  unfold half
  omega

private theorem queryTotal {m l p : ℕ} (r : Fin m → ℕ) (c : Fin l → ℕ)
    (bounds : ∀ j, c j ≤ m) (same : ∑ i, r i = ∑ j, c j)
    (op : Odd p) (ol : Odd l) :
    2 * (∑ v, query p r c v) + (m + l*p) = (m + l*p)^2 := by
  have rowSum : 2 * (∑ i : Fin m, i.val) + m = m^2 := by
    rw [Fin.sum_univ_eq_sum_range (fun x => x) m, mul_comm, sum_range_id_mul_two,
      Nat.mul_sub, mul_one, sq]
    have : m ≤ m * m := by nlinarith
    omega
  have colSum : (∑ j, (m - c j)) + (∑ i, r i) = l * m := by
    rw [same, ← sum_add_distrib]
    simpa using (sum_const_nat (s := univ) (m := m)
      (f := fun j => m - c j + c j) (fun j _ => Nat.sub_add_cancel (bounds j)))
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [query, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    ← mul_sum]
  have inn : 2 * (half p + p * half l) + 1 = p * l := by
    linarith [twiceHalf op, congrArg (fun v => p*v) (twiceHalf ol)]
  linarith [congrArg (fun v => l*p*v) inn, congrArg (fun v => p*v) colSum]

/-- The padded query is realizable, nearly regular, and encodes the original table count
even when the given margins are infeasible. See `thm:padded`. -/
theorem paddedQuery {m n p k : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hr : ∀ i, r i ≤ n) (hc : ∀ j, c j ≤ m) (total : ∑ i, r i = ∑ j, c j)
    (prime : p.Prime) (odd : Odd p) (hp : m < p) (hn : n < p) (hk : 3 ≤ k) :
    let b := (p ^ k - n) / 2
    let z := p ^ k - n - b
    let s := query p (fun i => r i + b)
      (Fin.append (Fin.append c (fun _ : Fin b => m)) (fun _ : Fin z => 0))
    let N := m + p ^ (k+1)
    Fintype.card (Players m (n+b+z) p) = N ∧ Nonempty (Fiber s) ∧
      (∀ v, 2 * s v + 1 ≤ N + 4*p^2 ∧ N ≤ 2 * s v + 1 + 4*p^2) ∧
      Nat.card (Fiber s) ≡ 2^half (p^(k+1)) * Nat.card (Tables r c) [MOD p] := by
  let b := (p ^ k - n) / 2
  let z := p ^ k - n - b
  let l := n + b + z
  let r' (i : Fin m) := r i + b
  let c' : Fin l → ℕ := Fin.append (Fin.append c (fun _ : Fin b => m)) (fun _ : Fin z => 0)
  have p3 : 3 ≤ p := by
    have := prime.two_le
    have := Nat.odd_iff.mp odd
    omega
  have le : n < p ^ k := hn.trans_le (by
    simpa using (Nat.pow_le_pow_right prime.pos (show 1 ≤ k by omega)))
  have size : l = p ^ k := by unfold l z b; omega
  have ol : Odd l := size.symm ▸ odd.pow
  have hsize : l * p = p ^ (k+1) := by rw [size, pow_succ]
  have rowClose : ∀ i, r' i ≤ half l + p ∧ half l ≤ r' i + p := by
    intro i
    have := hr i
    unfold r' b half
    omega
  have colBound : ∀ j, c' j ≤ m := by
    intro j
    refine Fin.addCases (fun u => ?_) (fun u => ?_) j
    · refine Fin.addCases (fun v => ?_) (fun v => ?_) u
      · simpa [c'] using hc v
      · simp [c']
    · simp [c']
  have balance : (∑ i, r' i) = ∑ j, c' j := by
    unfold c'
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [Fin.sum_univ_add]
    simp [r', sum_add_distrib, total, mul_comm]
  have large : 2 * (4*p^2) ≤ m + l*p := by
    rw [hsize]
    have h : p^(3+1) ≤ p^(k+1) := Nat.pow_le_pow_right prime.pos (by omega)
    have hh : 8 ≤ p^2 := by nlinarith
    apply le_trans _ (le_trans h (Nat.le_add_left _ m))
    norm_num
    nlinarith [Nat.mul_le_mul_right (p^2) hh]
  let s := query p r' c'
  have card : Fintype.card (Players m l p) = m + l*p := by simp [Players]
  have realizable := feasible s (4*p^2)
    (by rw [card]; exact queryTotal r' c' colBound balance odd ol)
    (by rw [card]; exact large)
    (by rw [card]; exact close r' c' hp odd ol rowClose)
  have : Fact p.Prime := ⟨prime⟩
  have : NeZero p := ⟨prime.ne_zero⟩
  have : NeZero l := ⟨by omega⟩
  have reduction := congruence r' c' hp odd colBound size
  rw [show Nat.card (Tables r' c') = Nat.card (Tables r c) from padCount r c b z,
    mul_comm p l, hsize] at reduction
  dsimp only
  rw [← hsize]
  exact ⟨card, realizable, close r' c' hp odd ol rowClose, by rwa [hsize]⟩

end ScoreLift
