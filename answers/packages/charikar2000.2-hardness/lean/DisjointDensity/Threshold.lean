module

public import DisjointDensity.ThresholdDefs
public import DisjointDensity.Reduction

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

variable {V : Type}

private theorem square_iff (G : Arc V) (S T : Finset V) (hs : S.Nonempty)
    (ht : T.Nonempty) (p q : ℕ) (hq : 0 < q) :
    p^2 * #S * #T ≤ q^2 * (edges G S T)^2 ↔ (p:ℝ)/q ≤ density G S T := by
  have hs' := card_pos.mpr hs
  have ht' := card_pos.mpr ht
  unfold density scale
  conv_rhs => rw [div_le_div_iff₀ (by positivity) (by positivity),
    ← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), mul_comm _ ((q : ℝ)^2), ← mul_assoc]
  norm_cast

/-- Integer verification at a rational threshold. See `lem:squared`. -/
theorem squared (V : Type) (G : Arc V) (p q : ℕ) (hq : 0 < q) :
    AtLeast G p q ↔ ∃ S T : Finset V, S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧
      (p:ℝ)/q ≤ density G S T := by
  constructor
  · rintro ⟨S,T,hs,ht,hd,h⟩
    exact ⟨S,T,hs,ht,hd,(square_iff G S T hs ht p q hq).mp h⟩
  · rintro ⟨S,T,hs,ht,hd,h⟩
    exact ⟨S,T,hs,ht,hd,(square_iff G S T hs ht p q hq).mpr h⟩

private theorem test_iff (G : Arc V) (M B : ℕ) (hm : 0 < M) (hb : 2*B ≤ M^2) :
    AtLeast G (M^2 - 2*B) M ↔ Accepts G M B := by
  have he (d : ℝ) : ((M^2 - 2*B : ℕ) : ℝ) / M ≤ d ↔ Meets M B d := by
    rw [div_le_iff₀ (by positivity), Nat.cast_sub hb]
    push_cast
    unfold Meets
    constructor <;> intro h <;> linarith
  rw [squared V G _ _ hm]
  simp only [he, Accepts]

private theorem pad_simple {F : Arc V} (h : Simple F) : Simple (padCompl F) := by
  exact ⟨fun p hp => hp.1 rfl, fun p q hp =>
    ⟨hp.1.symm, fun ⟨hu, hv, he⟩ => hp.2 ⟨hv, hu, h.2 _ _ he⟩⟩⟩

variable [Fintype V]

local instance (priority := high) : DecidableEq (V × Bool) := Classical.typeDecidableEq _

private def originals (S : Finset (V × Bool)) : Finset V :=
  univ.filter fun v => (v,false) ∈ S

private theorem pad_cost (F : Arc V) (S : Finset (V × Bool)) :
    edges (padCompl F) S Sᶜ + edges F (originals S) (originals S)ᶜ = #S * #Sᶜ := by
  have h : edges F (originals S) (originals S)ᶜ = missing (padCompl F) S Sᶜ := by
    unfold edges missing
    apply card_bij (fun p _ => ((p.1,false),(p.2,false)))
    · intro p hp
      simp only [mem_filter, mem_product, originals, mem_univ, true_and, mem_compl] at hp
      simp [hp, padCompl]
    · intro p _ q _ he
      exact Prod.ext (congrArg (fun x => x.1.1) he) (congrArg (fun x => x.2.1) he)
    · rintro ⟨⟨p,b⟩,⟨q,c⟩⟩ h
      rw [mem_filter, mem_product, mem_compl] at h
      simp only [padCompl] at h
      have hne : (p,b) ≠ (q,c) := fun he => h.1.2 (he ▸ h.1.1)
      obtain ⟨rfl,rfl,he⟩ := not_not.mp ((not_and.mp h.2) hne)
      exact ⟨(p,q), by simp [originals, h.1.1, h.1.2, he], rfl⟩
  rw [h]
  unfold edges missing
  rw [card_filter_add_card_filter_not, card_product]


private theorem pad_bisects (F : Arc V) (k : ℕ) (hk : k ≤ (Fintype.card V)^2) :
    Bisects (padCompl F) ((Fintype.card V)^2-k) ↔ ∃ X : Finset V, k ≤ edges F X Xᶜ := by
  have hn : Fintype.card (V × Bool) = 2 * Fintype.card V := by
    simp [Nat.mul_comm]
  have he (S : Finset (V × Bool)) (hs : #S = Fintype.card V) :
      edges (padCompl F) S Sᶜ + edges F (originals S) (originals S)ᶜ = (Fintype.card V)^2 := by
    rw [pad_cost, card_compl, hs, hn, show 2 * Fintype.card V - Fintype.card V =
      Fintype.card V by omega, sq]
  constructor
  · rintro ⟨S,hs,hc⟩
    have hh := he S (by omega)
    change edges (padCompl F) S Sᶜ ≤ (Fintype.card V)^2-k at hc
    exact ⟨originals S, by omega⟩
  · rintro ⟨X,hX⟩
    let S := (X ×ˢ {false}) ∪ (Xᶜ ×ˢ {true})
    have hs : #S = Fintype.card V := by
      have hd : Disjoint (X ×ˢ {false}) (Xᶜ ×ˢ {true}) :=
        disjoint_product.mpr (.inr (by simp))
      have hle := card_le_univ X
      unfold S
      rw [card_union_of_disjoint hd, card_product, card_product, card_compl]
      simp [Nat.add_sub_of_le hle]
    have hh := he S hs
    have hu : originals S = X := by ext; simp [originals, S]
    rw [hu] at hh
    refine ⟨S, by omega, ?_⟩
    change edges (padCompl F) S Sᶜ ≤ (Fintype.card V)^2-k
    omega

/-- The transformation from Simple Max Cut to a regular simple graph with integral test.
See `thm:maxCut`. -/
theorem maxCut (V : Type) [Fintype V] [Nonempty V] (F : Arc V) (hF : Simple F)
    (k : ℕ) (hk : k ≤ (Fintype.card V)^2) :
    let G := build (padCompl F)
    let M := half (V × Bool)
    let a := Fintype.card V
    Simple G ∧ Regular G ((2*a-1) * width (V × Bool)) ∧
      Fintype.card (Point (V × Bool)) = 2*M ∧ M = 4*a^2*(2*a+1) ∧ 0 < M ∧
      (AtLeast G (M^2 - 2*(a^2-k)) M ↔ ∃ X : Finset V, k ≤ edges F X Xᶜ) := by
  let a := Fintype.card V
  let M := half (V × Bool)
  have ha : 1 ≤ a := Fintype.card_pos
  have hn : Fintype.card (V × Bool) = 2 * a := by simp [a, Nat.mul_comm]
  have hs : M = a * width (V × Bool) := by simp [M, half, hn]
  have hw : width (V × Bool) = 2*a*((2*a+1)*2) := by simp [width, Copies, hn]
  have hm : M = 4*a^2*(2*a+1) := by rw [hs,hw]; ring
  have hp : 0 < M := by rw [hm]; positivity
  have hb : 2*(a^2-k) ≤ M^2 := by
    have h : 2*a^2 ≤ M := by rw [hm]; nlinarith [Nat.zero_le (a^3)]
    have h' : M ≤ M^2 := by nlinarith
    omega
  obtain ⟨hG,hD⟩ := regular _ _ (pad_simple hF)
  rw [hn] at hD
  refine ⟨hG,hD,?_,hm,hp,?_⟩
  · change Fintype.card ((V × Bool) × Copies (V × Bool)) = 2*M
    rw [Fintype.card_prod, hn, mul_assoc, hs, width]
  · exact (test_iff _ _ _ hp hb).trans
      ((reduction _ _ a _ ha hn (Nat.sub_le (a^2) k)).trans (pad_bisects F k hk))

end DisjointDensity
