module

public import ScoreLift.RecoveryPrimes
public import ScoreLift.Padding
public import ScoreLift.Balance

@[expose] public section

namespace ScoreLift.Recovery

open Finset
open scoped BigOperators Classical

noncomputable section

variable {V W : Type} [Fintype V] [Fintype W]

def pullback (e : W ≃ V) (s : V → ℕ) (t : W → ℕ) (h : ∀ i, t i = s (e i))
    (F : Fiber s) : Fiber t := by
  refine ⟨fun i j => F.val (e i) (e j),⟨fun i => F.property.1.1 _,?_⟩,?_⟩
  · exact fun i j hij => F.property.1.2 _ _ (e.injective.ne hij)
  funext i
  rw [h,← congrFun F.property.2]
  unfold wins
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

def relabel (e : W ≃ V) (s : V → ℕ) (t : W → ℕ) (h : ∀ i, t i = s (e i)) :
    Fiber s ≃ Fiber t where
  toFun := pullback e s t h
  invFun := pullback e.symm t s (fun i => by rw [h,e.apply_symm_apply])
  left_inv F := by
    apply Subtype.ext
    funext i j
    simp [pullback]
  right_inv F := by
    apply Subtype.ext
    funext i j
    simp [pullback]

variable {m l p k : ℕ}

def asEquiv (s : Players m l p → ℕ) : Fin (asList s).length ≃ Players m l p :=
  let e : Players m l p ≃ Fin (m+l*p) :=
    (Equiv.sumCongr (Equiv.refl (Fin m)) finProdFinEquiv).trans finSumFinEquiv
  (Fin.castOrderIso (List.length_ofFn (f := s ∘ e.symm))).toEquiv.trans e.symm

lemma asScore (s : Players m l p → ℕ) (i) : (asList s).get i = s (asEquiv s i) := by
  exact List.get_ofFn _ _

lemma asLength (s : Players m l p → ℕ) :
    (asList s).length = Fintype.card (Players m l p) := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (asEquiv s)

def asFiber (s : Players m l p → ℕ) : Fiber s ≃ Fiber (asList s).get :=
  relabel (asEquiv s) s _ (asScore s)

lemma asCount (s : Players m l p → ℕ) : queryCount (asList s) = Nat.card (Fiber s) :=
  Nat.card_congr (asFiber s).symm

lemma asGroups (s : Players m l p → ℕ) (hp : 2 < p)
    (L H : Finset (Players m l p)) (hd : Disjoint L H) (hL : 0 < #L) (he : #L = #H)
    (hc : #(L ∪ H)ᶜ < p^2 + 2*p)
    (hl : ∀ i ∈ L, 2*s i + 1 + m = (asList s).length)
    (hu : ∀ i ∈ H, 2*s i + 1 = (asList s).length + m) :
    symmetricGroups m (asList s) (2*(p:ℝ)^2) := by
  let e := asEquiv s
  refine ⟨L.map e.symm.toEmbedding,H.map e.symm.toEmbedding,
    (disjoint_map _).mpr hd,by rw [card_map];exact hL,by rw [card_map,card_map];exact he,?_,?_,?_⟩
  · have h : #(L ∪ H)ᶜ ≤ 2*p^2 := by nlinarith [Nat.mul_le_mul_right p hp.le]
    rw [← map_union,card_compl,card_map,Fintype.card_fin,asLength,← card_compl]
    exact_mod_cast h
  · intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hi
    rw [asScore]
    change 2*s (e (e.symm v)) + 1 + m = _
    rw [e.apply_symm_apply]
    exact hl v hv
  intro i hi
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hi
  rw [asScore]
  change 2*s (e (e.symm v)) + 1 = _
  rw [e.apply_symm_apply]
  exact hu v hv

lemma wide (m : ℕ) (hp : 2 < p) (hk : 3 ≤ k) : 2*(4*p^2) < m+p^(k+1) := by
  have h₀ : 8 < p^2 := by nlinarith
  have h₁ : p^4 ≤ p^(k+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h₂ := Nat.mul_lt_mul_of_pos_right h₀ (show 0 < p^2 by omega)
  nlinarith

lemma list_band {s : List ℕ} (hn : ∀ i, 2*s.get i + 1 ≤ s.length + 4*p^2 ∧
    s.length ≤ 2*s.get i + 1 + 4*p^2) : band s (2*(p:ℝ)^2) := by
  intro i
  have h₁ : 2*(s.get i : ℝ) + 1 ≤ (s.length : ℝ) + 4*(p:ℝ)^2 := by
    exact_mod_cast (hn i).1
  have h₂ : (s.length : ℝ) ≤ 2*(s.get i : ℝ) + 1 + 4*(p:ℝ)^2 := by
    exact_mod_cast (hn i).2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma one_query {r c : List ℕ} (hk : 3 ≤ k) (hp : p ∈ chosen r c) :
    let s := scoresAt k r c p
    s.length = r.length+p^(k+1) ∧ promised r.length s (2*(p:ℝ)^2) ∧
      queryCount s ≡ 2^half (p^(k+1)) * Nat.card (Tables r.get c.get) [MOD p] := by
  obtain ⟨hr,hc,hb⟩ := chosen_input hp
  obtain ⟨hrow,hcol,ht⟩ := allowed.mp hb
  obtain ⟨prime,hp',_⟩ := chosen_info hp
  have odd := prime.odd_of_ne_two (by omega)
  have hpr : r.length < p := by omega
  have hpc : c.length < p := by omega
  let b := (p ^ k - c.length) / 2
  let z := p ^ k - c.length - b
  let q := query p (fun i => r.get i + b)
    (Fin.append (Fin.append c.get (fun _ : Fin b => r.length)) (fun _ : Fin z => 0))
  obtain ⟨hN,hf,hn,hcount⟩ :=
    paddedQuery r.get c.get hrow hcol ht prime odd hpr hpc hk
  have hlen : (asList q).length = r.length+p^(k+1) := (asLength q).trans hN
  have hnear (i) : 2*(asList q).get i + 1 ≤ (asList q).length + 4*p^2 ∧
      (asList q).length ≤ 2*(asList q).get i + 1 + 4*p^2 := by
    rw [asScore]
    generalize asEquiv q i = v
    rw [hlen]
    exact hn v
  refine ⟨hlen,⟨hf.map (asFiber q),list_band hnear,?_,?_⟩,?_⟩
  · obtain ⟨L,H,hd,hL,hH,hb',_,hc',hl,hu⟩ :=
      ScoreLift.split r.get c.get hr odd hpr hpc hk
    refine asGroups q (by omega) L H hd ?_ (hL.trans hH.symm) hc' ?_ ?_
    · rw [hL]
      exact Nat.mul_pos hb' prime.pos
    · rw [hlen]
      exact hl
    rw [hlen]
    exact hu
  · apply connected (asList q).get (4*p^2)
    · rw [Fintype.card_fin,hlen]
      exact wide _ (by omega) hk
    rw [Fintype.card_fin]
    exact hnear
  change queryCount (asList q) ≡ _ [MOD p]
  rw [asCount]
  exact hcount

end

end ScoreLift.Recovery
