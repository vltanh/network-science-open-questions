module

public import ScoreLift.Defs

@[expose] public section
open Finset
open scoped Classical BigOperators
noncomputable section
namespace ScoreLift

private theorem cutWins {V : Type} [Fintype V] (s : V → ℕ) (F : Fiber s)
    (U : Finset V) (closed : ∀ a ∈ U, ∀ b, F.val a b = true → b ∈ U) :
    2 * (∑ i ∈ U, s i) + #U = #U ^ 2 := by
  have row (i : V) (hi : i ∈ U) : s i = ∑ j ∈ U, (F.val i j).toNat := by
    rw [← congrFun F.property.2 i, wins]
    apply Eq.symm
    apply sum_subset (subset_univ U)
    intro j _ hj
    cases e : F.val i j with
    | false => rfl
    | true => exact (hj (closed i hi j e)).elim
  have cell (x y : V) :
      (F.val x y).toNat + (F.val y x).toNat + (if y = x then 1 else 0) = 1 := by
    by_cases h : x = y
    · subst y
      simp [F.property.1.1]
    rw [F.property.1.2 _ _ h, ite_eq_right (Ne.symm h)]
    cases F.val x y <;> rfl
  have twice := sum_congr (rfl : U = U) fun x _ =>
    sum_congr (rfl : U = U) fun y _ => cell x y
  simp only [sum_add_distrib, sum_ite_eq', sum_const, smul_eq_mul, mul_one] at twice
  rw [sum_comm (f := fun x y => (F.val y x).toNat), ← sum_congr rfl row] at twice
  simpa [two_mul, pow_two] using twice

/-- A strict score bound gives a directed walk from each vertex to every other
vertex. See `thm:connected`. -/
theorem connected {V : Type} [Fintype V] (s : V → ℕ) (d : ℕ)
    (width : 2 * d < Fintype.card V)
    (near : ∀ v, 2 * s v + 1 ≤ Fintype.card V + d ∧ Fintype.card V ≤ 2 * s v + 1 + d)
    (F : Fiber s) (x y : V) :
    Relation.ReflTransGen (fun i j => F.val i j = true) x y := by
  let R := Relation.ReflTransGen (fun i j => F.val i j = true)
  let U : Finset V := univ.filter (R x)
  have mem : ∀ j, j ∈ U ↔ R x j := fun j => by simp [U]
  have closed : ∀ a ∈ U, ∀ b, F.val a b = true → b ∈ U := by
    intro a ha b h
    exact (mem b).mpr (((mem a).mp ha).tail h)
  have bot := cutWins s F U closed
  have top := cutWins s F univ (fun _ _ b _ => mem_univ b)
  rw [card_univ, ← sum_add_sum_compl U s] at top
  have pos : 0 < #U := card_pos.mpr ⟨x, (mem x).mpr .refl⟩
  have low : #U * Fintype.card V ≤ 2 * (∑ i ∈ U, s i) + #U + #U * d := by
    simpa [sum_add_distrib, ← mul_sum] using sum_le_sum (s := U) fun i _ => (near i).2
  have big : Fintype.card V ≤ #U + d := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [mul_add, ← sq, ← bot]
    exact low
  by_contra h
  have notmem : y ∉ U := fun hy => h ((mem y).mp hy)
  have co : 0 < #Uᶜ := card_pos.mpr ⟨y, mem_compl.mpr notmem⟩
  have count : #U + #Uᶜ = Fintype.card V := by
    rw [card_compl, Nat.add_sub_of_le (card_le_univ U)]
  have high : 2 * (∑ i ∈ Uᶜ, s i) + #Uᶜ ≤ #Uᶜ * (Fintype.card V + d) := by
    simpa [sum_add_distrib, ← mul_sum] using sum_le_sum (s := Uᶜ) fun i _ => (near i).1
  have gt := Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left (show d < #U by omega)
    (Fintype.card V)) co
  have diff : #U ^ 2 + #Uᶜ * (Fintype.card V + #U) = Fintype.card V ^ 2 := by
    rw [← count]; ring
  omega

/-- The forced columns give equal sets of players at symmetric scores, with a
quadratic bound on the size of the complement. See `thm:split`. -/
theorem split {m n p k : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (pm : 0 < m) (odd : Odd p) (hp : m < p) (hn : n < p) (hk : 3 ≤ k) :
    let b := (p ^ k - n) / 2
    let z := p ^ k - n - b
    let s := query p (fun i => r i + b)
      (Fin.append (Fin.append c (fun _ : Fin b => m)) (fun _ : Fin z => 0))
    let N := m + p ^ (k+1)
    ∃ L H : Finset (Players m (n+b+z) p),
      Disjoint L H ∧ #L = b*p ∧ #H = b*p ∧ 0 < b ∧
      #(L ∪ H)ᶜ = m + p*n + p*(z-b) ∧ #(L ∪ H)ᶜ < p^2 + 2*p ∧
      (∀ v ∈ L, 2*s v + 1 + m = N) ∧ (∀ v ∈ H, 2*s v + 1 = N + m) := by
  let b := (p ^ k - n) / 2
  let z := p ^ k - n - b
  let l := n+b+z
  have pp : 2 ≤ p := by omega
  have pe : p^2 ≤ p^k := Nat.pow_le_pow_right (by omega) (by omega)
  have nl : n+2 ≤ p^k := by nlinarith
  have size : l = p^k := by unfold l z b; omega
  have ol : Odd l := size.symm ▸ odd.pow
  have halfP : 2 * half p + 1 = p := by obtain ⟨a,h⟩ := odd; unfold half; omega
  have halfL : 2 * half l + 1 = l := by obtain ⟨a,h⟩ := ol; unfold half; omega
  have mid : 2 * (half p + p * half l) + 1 = p ^ (k+1) := by
    rw [pow_succ, ← size]
    linarith [congrArg (fun a => p*a) halfL]
  have bz : b ≤ z := by unfold z b; omega
  have gap : z-b ≤ 1 := by unfold z b; omega
  let il (u : Fin b × Fin p) : Players m l p :=
    .inr (Fin.castAdd z (Fin.natAdd n u.1), u.2)
  let ih (u : Fin b × Fin p) : Players m l p :=
    .inr (Fin.natAdd (n+b) (Fin.castLE bz u.1), u.2)
  let L := univ.image il
  let H := univ.image ih
  have ilinj : Function.Injective il := by
    intro v w h
    have t := Prod.mk.inj (Sum.inr.inj h)
    exact Prod.ext (Fin.natAdd_injective _ _ (Fin.castAdd_injective _ _ t.1)) t.2
  have ihinj : Function.Injective ih := by
    intro v w h
    have t := Prod.mk.inj (Sum.inr.inj h)
    exact Prod.ext (Fin.castLE_injective bz (Fin.natAdd_injective _ _ t.1)) t.2
  have cl : #L = b*p := by simp [L, card_image_of_injective _ ilinj]
  have ch : #H = b*p := by simp [H, card_image_of_injective _ ihinj]
  have disj : Disjoint L H := by
    refine disjoint_left.mpr ?_
    intro v hv hw
    obtain ⟨a, _, rfl⟩ := mem_image.mp hv
    obtain ⟨u, _, eq⟩ := mem_image.mp hw
    have h := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj eq)).1
    simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_castLE] at h
    omega
  have rest : #(L ∪ H)ᶜ = m + p*n + p*(z-b) := by
    rw [card_compl, card_union_of_disjoint disj, cl, ch]
    have eq : Fintype.card (Players m l p) = m + (n+b+z)*p := by simp [Players,l]
    have bound := Nat.mul_le_mul_left p bz
    have sum : m + (n+b+z)*p = m + p*n + p*z + b*p := by ring
    rw [eq, Nat.mul_sub, sum, mul_comm b p]
    omega
  refine ⟨L,H,disj,cl,ch,by omega,rest,?_,?_,?_⟩
  · rw [rest]
    have pn := Nat.mul_lt_mul_of_pos_left hn (by omega : 0 < p)
    have small := Nat.mul_le_mul_left p gap
    nlinarith
  · intro v hv
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    simp only [il, query]
    rw [Fin.append_left, Fin.append_right, Nat.sub_self, add_zero]
    change 2 * (half p + p * half l) + 1 + m = m + p^(k+1)
    omega
  · intro v hv
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    simp only [ih, query]
    rw [Fin.append_right, Nat.sub_zero]
    change 2 * (half p + p * half l + m) + 1 = m + p^(k+1) + m
    omega

end ScoreLift
