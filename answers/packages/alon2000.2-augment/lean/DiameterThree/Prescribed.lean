module

public import DiameterThree.CoreLimit
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DiameterThree

variable {V : Type} [Fintype V]

-- A prescribed monochromatic set leaves only the colors of its complement free.
private def prescribedColor {L : ℕ} (a : Fin L) (S : Finset V) : Finset (V → Fin L) :=
  univ.filter fun f => ∀ v ∈ S, f v = a

private lemma count_prescribed {L : ℕ} (a : Fin L) (S : Finset V) :
    #(prescribedColor a S) * L^S.card ≤ L^(Fintype.card V) := by
  let C := univ \ S
  let r := fun (f : V → Fin L) (x : ↥C) => f x
  have bound : #(prescribedColor a S) ≤ #(univ : Finset (↥C → Fin L)) := by
    refine card_le_card_of_injOn r (fun _ _ => mem_univ _) ?_
    intro f hf g hg eq
    funext x
    by_cases e : x ∈ S
    · exact ((mem_filter.mp hf).2 x e).trans ((mem_filter.mp hg).2 x e).symm
    · exact congrFun eq ⟨x,mem_sdiff.mpr ⟨mem_univ _,e⟩⟩
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at bound
  apply (Nat.mul_le_mul_right (L^S.card) bound).trans
  have hc : #C + #S = Fintype.card V := by
    rw [show C = univ \ S from rfl, card_sdiff_of_subset (subset_univ S), card_univ]
    exact Nat.sub_add_cancel (card_le_univ _)
  rw [← pow_add,hc]

private def overloaded {L : ℕ} (s : ℕ) (a : Fin L) (A : Finset V) : Finset (V → Fin L) :=
  (A.powersetCard s).biUnion (prescribedColor a)

private lemma count_overloaded {L : ℕ} (s : ℕ) (a : Fin L) (A : Finset V) :
    #(overloaded s a A) * L^s ≤ 2^A.card * L^(Fintype.card V) := by
  have sub : A.powersetCard s ⊆ A.powerset :=
    fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
  unfold overloaded
  apply (Nat.mul_le_mul_right (L^s) card_biUnion_le).trans
  rw [sum_mul]
  have h : ∀ S ∈ A.powersetCard s,
      #(prescribedColor a S) * L^s ≤ L^(Fintype.card V) := by
    intro S hS
    rw [← (mem_powersetCard.mp hS).2]
    exact count_prescribed a S
  apply (sum_le_card_nsmul _ _ _ h).trans
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_le_card sub).trans (card_powerset A).le)

-- A large color class meets each specified neighborhood in fewer than s vertices.
private lemma sparse_selection (A : V → Finset V) (d L s k : ℕ) (hL : 0 < L)
    (ha : ∀ v, #(A v) ≤ d+1) (hk : L*k ≤ Fintype.card V)
    (hcount : Fintype.card V * L * 2^(d+1) < L^s) :
    ∃ X : Finset V, #X = k ∧ ∀ v, #(A v ∩ X) < s := by
  let bad := fun p : V × Fin L => overloaded s p.2 (A p.1)
  let allBad := univ.biUnion bad
  have h : #allBad * L^s ≤ Fintype.card V * L * 2^(d+1) * L^(Fintype.card V) := by
    unfold allBad
    apply (Nat.mul_le_mul_right (L^s) card_biUnion_le).trans
    rw [sum_mul]
    have each : ∀ p ∈ (univ : Finset (V × Fin L)),
        #(bad p) * L^s ≤ 2^(d+1) * L^(Fintype.card V) := by
      intro p _
      exact (count_overloaded s p.2 _).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (ha p.1)))
    apply (sum_le_card_nsmul _ _ _ each).trans
    simp only [smul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,mul_assoc,le_refl]
  have lim : #allBad < #(univ : Finset (V → Fin L)) := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin]
    have lt := h.trans_lt (Nat.mul_lt_mul_of_pos_right hcount (by positivity))
    rw [mul_comm (L^s)] at lt
    exact lt_of_mul_lt_mul_right lt (Nat.zero_le _)
  obtain ⟨f,_,hf⟩ := exists_mem_notMem_of_card_lt_card lim
  let _ : NeZero L := ⟨hL.ne'⟩
  obtain ⟨a,ha'⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f
    (show Fintype.card (Fin L) * k ≤ Fintype.card V by simpa using hk)
  obtain ⟨X,hX,hk'⟩ := exists_subset_card_eq ha'
  refine ⟨X,hk',fun v => ?_⟩
  by_contra! large
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq large
  apply hf
  refine mem_biUnion.mpr ⟨(v,a),mem_univ _,?_⟩
  refine mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨hS.trans inter_subset_left,hs⟩,?_⟩
  exact mem_filter.mpr ⟨mem_univ _,fun x hx => (mem_filter.mp (hX (mem_inter.mp (hS hx)).2)).2⟩

private def closedBall (G : SimpleGraph V) (v : V) : Finset V :=
  insert v (G.neighborFinset v)

private lemma closed_member {G : SimpleGraph V} {v w : V} :
    w ∈ closedBall G v ↔ Step G v w := by
  simp [closedBall,Step,eq_comm]

private lemma closed_card (G : SimpleGraph V) (v : V) :
    #(closedBall G v) = G.degree v + 1 := by
  rw [closedBall,card_insert_of_notMem (G.notMem_neighborFinset_self v),
    SimpleGraph.card_neighborFinset_eq_degree]

-- Each selected vertex receives a second copy. A closed neighborhood acquires
-- one vertex for each selected member, and all steps lift between fibers.
private lemma duplicate (G : SimpleGraph V) (d D : ℕ) (hd : Bounded G d) (hD : d ≤ D)
    (hr : Three G) (X : Finset V)
    (hx : ∀ v, #(closedBall G v ∩ X) < D-d+1) :
    Fintype.card V + X.card ∈ orders D := by
  let W := V ⊕ ↥X
  let i : V → W := Sum.inl
  let p : W → V := Sum.elim id Subtype.val
  let j : V → W := fun x => if h : x ∈ X then Sum.inr ⟨x,h⟩ else i x
  let R : W → W → Prop := fun x y => Step G (p x) (p y)
  let K := SimpleGraph.fromRel R
  have step (x y : W) (h : Step G (p x) (p y)) : Step K x y := by
    by_cases l : x = y
    · exact .inl l
    · exact .inr ((SimpleGraph.fromRel_adj R x y).mpr ⟨l,.inl h⟩)
  refine ⟨W,inferInstance,K,by simp [W],?_,?_⟩
  · intro x
    let A := closedBall G (p x)
    have sub : closedBall K x ⊆ A.image i ∪ (A ∩ X).image j := by
      intro y hy
      have mem : p y ∈ A := by
        apply closed_member.mpr
        rcases closed_member.mp hy with rfl | e
        · exact .inl rfl
        · rcases ((SimpleGraph.fromRel_adj R x y).mp e).2 with h|h
          · exact h
          · exact back h
      rcases y with y | y
      · exact mem_union_left _ (mem_image.mpr ⟨y,mem,rfl⟩)
      · exact mem_union_right _ (mem_image.mpr
          ⟨y.val,mem_inter.mpr ⟨mem,y.property⟩,by simp [j,y.property]⟩)
    have z : #(closedBall K x) ≤ #A + #(A ∩ X) :=
      (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
    rw [closed_card, show #A = G.degree (p x)+1 from closed_card _ _] at z
    have a := hd (p x)
    have b : #(A ∩ X) < D-d+1 := hx (p x)
    have bound : ∀ a b c : ℕ, a+1 ≤ b+1+c → b ≤ d → c < D-d+1 → a ≤ D := by
      intros; omega
    exact bound _ _ _ z a b
  · intro x y
    obtain ⟨u,v,a,b,c⟩ := hr (p x) (p y)
    exact ⟨i u,i v,step _ _ a,step _ _ b,step _ _ c⟩

private lemma exponential (d : ℕ) (hd : 20 ≤ d) : d^4 < 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have h := Nat.pow_le_pow_left (show 10*(d+1) ≤ 11*d by omega) 4
    rw [mul_pow,mul_pow] at h
    rw [pow_succ 2 d]
    linarith [Nat.zero_le (d^4)]

private lemma color_bound {d N J s : ℕ} (hd : 20 ≤ d) (hj : 2*2^J ≤ d)
    (hn : N ≤ d^3) (hs : 2*d ≤ J*s) :
    N * 2^J * 2^(d+1) < (2^J)^s := by
  calc
    _ = N * (2*2^J) * 2^d := by rw [pow_succ]; ring
    _ ≤ d^3*d*2^d := Nat.mul_le_mul_right _ (Nat.mul_le_mul hn hj)
    _ < 2^d*2^d := Nat.mul_lt_mul_of_pos_right (exponential _ hd) (by positivity)
    _ = 2^(2*d) := by rw [two_mul,pow_add]
    _ ≤ (2^J)^s := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hs

-- The gap between the cubes gives J*(D-d) ≥ 2*D, as required by the coloring bound.
private lemma scaled_gap {ε : ℝ} {d D J : ℕ} (hD : 0 < D) (hd : d ≤ D)
    (hJ : 6 ≤ (J:ℝ)*ε) (hn : (d:ℝ)^3 ≤ (1-ε)*(D:ℝ)^3) :
    2*d ≤ J*(D-d+1) := by
  have p : 0 < (D:ℝ) := by exact_mod_cast hD
  have z : ε*(D:ℝ)^3 ≤ 3*(D:ℝ)^2*((D:ℝ)-d) := by
    linarith only [hn, mul_nonneg (sq_nonneg ((D:ℝ)-d))
      (show 0 ≤ 2*(D:ℝ)+d by positivity)]
  have w : 2*(D:ℝ) ≤ (J:ℝ)*((D:ℝ)-d) := by
    apply le_of_mul_le_mul_left _ (show 0 < 3*(D:ℝ)^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg J),
      mul_le_mul_of_nonneg_right hJ (show 0 ≤ (D:ℝ)^3 by positivity)]
  rw [← Nat.cast_sub hd] at w
  have u : 2*D ≤ J*(D-d) := by exact_mod_cast w
  exact (Nat.mul_le_mul_left 2 hd).trans (u.trans (Nat.mul_le_mul_left J (by omega)))

private lemma scaled_count {n L d : ℕ} (hn : n ≤ (d+1)^3)
    (hN : (1-1/((L:ℝ)+1))*((d:ℝ)+1)^3 ≤ (coreOrder d:ℝ)-(d:ℝ)^2) :
    L*(n-coreOrder d) ≤ coreOrder d := by
  have h : (1-1/((L:ℝ)+1))*(n:ℝ) ≤ coreOrder d := by
    have a : 0 ≤ 1-1/((L:ℝ)+1) := sub_nonneg.mpr (div_le_one_of_le₀
      (by linarith [Nat.cast_nonneg (α := ℝ) L]) (by positivity))
    have b : (n:ℝ) ≤ ((d:ℝ)+1)^3 := by exact_mod_cast hn
    exact (mul_le_mul_of_nonneg_left b a).trans (hN.trans (sub_le_self _ (sq_nonneg _)))
  field_simp at h
  have k : (L:ℝ)*n ≤ (L:ℝ)*coreOrder d + coreOrder d := by linarith
  have t : L*n ≤ L*coreOrder d + coreOrder d := by exact_mod_cast k
  rw [Nat.mul_sub]
  omega

private lemma interpolate_core {n D J d : ℕ} (hd : 20 ≤ d) (hD : d ≤ D)
    (hJ : 2*2^J ≤ d) (hn : d^3 ≤ n) (hk : 2^J*(n-coreOrder d) ≤ coreOrder d)
    (hs : 2*d ≤ J*(D-d+1)) : n ∈ orders D := by
  have ge : 7 ≤ d := by omega
  obtain ⟨⟨V,inst,G,a,b,r⟩,_,le⟩ := core_exists ge
  have hn' : coreOrder d ≤ d^3 := le.trans (moore_cube ge)
  have q : ∀ v, #(closedBall G v) ≤ d+1 := by
    intro v
    rw [closed_card]
    exact Nat.add_le_add_right (b v) _
  obtain ⟨X,hX,lim⟩ := sparse_selection (closedBall G) d (2^J) (D-d+1)
    (n-coreOrder d) (by positivity) q (by rwa [a]) (by rw [a]; exact color_bound hd hJ hn' hs)
  have w := duplicate G d D b hD r X lim
  rwa [a,hX,Nat.add_sub_of_le (hn'.trans hn)] at w

private lemma clique_order {n D : ℕ} (hn : n ≤ D+1) : n ∈ orders D := by
  let G : SimpleGraph (Fin n) := ⊤
  refine ⟨Fin n,inferInstance,G,Fintype.card_fin n,?_,?_⟩
  · intro i
    have e := SimpleGraph.degree_lt_card_verts (G := G) i
    rw [Fintype.card_fin] at e
    convert (show G.degree i ≤ D by omega) using 1
    congr 1
    exact Subsingleton.elim _ _
  · exact fun i j =>
      ⟨i,j,.inl rfl,or_iff_not_imp_left.mpr (SimpleGraph.top_adj i j).mpr,.inl rfl⟩

/-- Every positive order up to any fixed fraction of D³ admits a graph of diameter at most three. See `thm:prescribedOrder`. -/
theorem prescribedOrder (ε : ℝ) (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ n : ℕ, 0 < n → (n:ℝ) ≤ (1-ε)*(D:ℝ)^3 →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        Fintype.card V = n ∧ Bounded G D ∧ Three G := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (6/ε)
  have j : 6 ≤ (J:ℝ)*ε := ((div_lt_iff₀ hε).mp hJ).le
  obtain ⟨m₀,_,hck⟩ := ck_lower (1/(((2^J : ℕ):ℝ)+1)) (by positivity)
  let m := max m₀ (max 20 (2*2^J))
  refine ⟨max m (m^3),fun D hD n _ hsmall => ?_⟩
  by_cases first : n ≤ D+1
  · exact clique_order first
  obtain ⟨d,hm,hd,hn,hu⟩ := scale (n := n) (D := D) (m := m) (by omega) (by omega)
  have nle : n ≤ D^3 := by
    have q := hsmall.trans (mul_le_of_le_one_left
      (show 0 ≤ (D:ℝ)^3 by positivity) (by linarith))
    exact_mod_cast q
  rw [min_eq_left nle] at hu
  have h20 : 20 ≤ d := by unfold m at hm; omega
  have h2 : 2*2^J ≤ d := by unfold m at hm; omega
  have hN := hck d (by unfold m at hm; omega)
  have k := scaled_count hu hN
  refine interpolate_core h20 hd h2 hn k (scaled_gap (by omega) hd j ?_)
  exact le_trans (show (d:ℝ)^3 ≤ n by exact_mod_cast hn) hsmall

private lemma exact_of_order {n D : ℕ} (hn : D < n) (h : n ∈ orders D) :
    ExactWitness n D 0 := by
  obtain ⟨V,I,G,rfl,b,t⟩ := h
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  apply saturate _ hn
  refine ⟨V,I,G,⊥,rfl,b,three_conn t,fun _ _ e => False.elim e,?_,?_⟩
  · simp
  · simpa using t

/-- Exact range of counterexamples to a proposed additive saving bound below any fixed fraction of D³. See `thm:exactCriterion`. -/
theorem exactCriterion (c : ℝ) (hc : c < 1) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ n : ℕ, ∀ B : ℝ, B ≤ c*(D:ℝ)^3 →
      ((∃ b, ExactWitness n D b ∧ (b:ℝ) + B < n) ↔ D < n ∧ B < n) := by
  -- At orders above β*D³ the connected transfer saves at least β²*D³.
  let β := (1 + max c 0)/2
  have hβ : 0 < β := by unfold β; linarith [le_max_right c (0:ℝ)]
  have hβ' : β < 1 := by unfold β; linarith [max_lt hc (by norm_num : (0:ℝ) < 1)]
  have hgap : c < β^2 := by
    have h : c ≤ 2*β-1 := by unfold β; linarith [le_max_left c (0:ℝ)]
    linarith [sq_pos_of_pos (sub_pos.mpr hβ')]
  obtain ⟨D₁,hord⟩ := prescribedOrder (1-β) (by linarith)
  obtain ⟨m,hm,hck⟩ := ck_lower (1-β) (by linarith)
  have e : 1-(1-β) = β := by ring
  rw [e] at hord hck
  refine ⟨max D₁ (max m (m^3)),fun D hD n B hB => ⟨?_,?_⟩⟩
  · rintro ⟨b,⟨W,I,G,H,q,_,⟨v,hv⟩,_⟩,hb⟩
    refine ⟨?_,by linarith [Nat.cast_nonneg (α := ℝ) b]⟩
    rw [← q,← hv]
    exact SimpleGraph.degree_lt_card_verts (G := G) v
  rintro ⟨hn,hBn⟩
  by_cases small : (n:ℝ) ≤ β*(D:ℝ)^3
  · have u := hord D (by omega) n (by omega) small
    exact ⟨0, exact_of_order hn u, by simpa using hBn⟩
  obtain ⟨d,g,l,t,u⟩ := scale (n := n) (D := D) (m := m) (by omega) (by omega)
  have a : 7 ≤ d := hm.trans g
  have q : coreOrder d ≤ n := ((core_exists a).2.2.trans (moore_cube a)).trans t
  have hmin : β*(D:ℝ)^3 ≤ ((min n (D^3) : ℕ):ℝ) := by
    rw [Nat.cast_min,Nat.cast_pow]
    exact le_min (le_of_not_ge small) (mul_le_of_le_one_left (by positivity) hβ'.le)
  have lo := hmin.trans (show ((min n (D^3) : ℕ):ℝ) ≤ ((d:ℝ)+1)^3 by exact_mod_cast u)
  have large := (mul_le_mul_of_nonneg_left lo hβ.le).trans (hck d g)
  have pos : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
  have gap := hB.trans_lt (mul_lt_mul_of_pos_right hgap (show 0 < (D:ℝ)^3 by positivity))
  refine ⟨_,saturate (attain a l q) hn,?_⟩
  push_cast [Nat.cast_sub q, Nat.cast_sub (show 1 ≤ d by omega)]
  linarith only [large,gap,Nat.cast_nonneg (α := ℝ) d]

end DiameterThree
