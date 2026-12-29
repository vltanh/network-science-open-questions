module

public import DisjointDensity.Threshold

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

namespace Clique

variable {V : Type} {H : Arc V}

def base (p : Dart H) := p.val.1
def localCount (S : Finset (Dart H)) (u : V) := #(S.filter fun p => base p = u)

def internal (p q : Dart H) := base p = base q
def matched (p q : Dart H) := p.val.swap = q.val

theorem split (hh : Simple H) (S T : Finset (Dart H)) :
    missing (cliqueComp H) S T = edges internal S T + edges matched S T := by
  let A := (S ×ˢ T).filter fun p => internal p.1 p.2
  let B := (S ×ˢ T).filter fun p => matched p.1 p.2
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    rintro ⟨p,q⟩ ha hb
    have hi : p.val.1 = q.val.1 := (mem_filter.mp ha).2
    have hj : p.val.swap = q.val := (mem_filter.mp hb).2
    rw [← hj] at hi
    change p.val.1 = p.val.2 at hi
    exact hh.1 _ (hi.symm ▸ p.property)
  have he : ((S ×ˢ T).filter fun p => ¬cliqueComp H p.1 p.2) = A ∪ B := by
    ext ⟨p,q⟩
    rw [mem_filter,mem_union,mem_filter,mem_filter]
    simp only [cliqueComp,internal,base,matched,ne_eq]
    tauto
  exact (congrArg card he).trans (card_union_of_disjoint hd)

theorem extLoss (S T A B : Finset (Dart H)) :
    edges matched A B ≤ edges matched S T + #(A \ S) + #(B \ T) := by
  let W := (A ×ˢ B).filter fun p => matched p.1 p.2
  let X := W.filter fun p => p.1 ∈ S
  have hx := card_filter_add_card_filter_not (s := W) (fun p => p.1 ∈ S)
  have hy := card_filter_add_card_filter_not (s := X) (fun p => p.2 ∈ T)
  have hf : #(X.filter fun p => p.2 ∈ T) ≤ edges matched S T := by
    apply card_le_card
    intro p hp
    simp only [X, W, mem_filter, mem_product] at hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hp.1.2, hp.2⟩,hp.1.1.2⟩
  have h₁ : #(W.filter fun p => p.1 ∉ S) ≤ #(A \ S) := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact mem_sdiff.mpr ⟨(mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1,
        (mem_filter.mp hp).2⟩
    · intro p hp q hq h
      have hp' : p.1.val.swap = p.2.val := (mem_filter.mp (mem_filter.mp hp).1).2
      have hq' : q.1.val.swap = q.2.val := (mem_filter.mp (mem_filter.mp hq).1).2
      exact Prod.ext h (Subtype.ext (by rw [← hp', ← hq', h]))
  have h₂ : #(X.filter fun p => p.2 ∉ T) ≤ #(B \ T) := by
    apply card_le_card_of_injOn Prod.snd
    · intro p hp
      exact mem_sdiff.mpr
        ⟨(mem_product.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1).2,
          (mem_filter.mp hp).2⟩
    · intro p hp q hq h
      have hp' : p.1.val.swap = p.2.val :=
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
      have hq' : q.1.val.swap = q.2.val :=
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).2
      exact Prod.ext (Subtype.ext (Prod.swap_injective (by rw [hp', hq', h]))) h
  change #X + _ = #W at hx
  change #W ≤ _
  omega

variable [Fintype V]

def allAt (H : Arc V) (X : Finset V) := univ.filter fun p : Dart H => base p ∈ X

@[simp] theorem mem_allAt {p : Dart H} {X : Finset V} :
    p ∈ allAt H X ↔ base p ∈ X := by simp [allAt]

theorem localReg {k : ℕ} (hr : Regular H k) (u : V) :
    localCount (univ : Finset (Dart H)) u = k := by
  rw [← hr u, localCount]
  apply card_bij fun p _ => p.val.2
  · intro p hp
    have h : p.val.1 = u := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_univ _, h ▸ p.property⟩
  · intro p hp q hq h
    exact Subtype.ext (Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h)
  · intro v hv
    exact ⟨⟨(u,v),(mem_filter.mp hv).2⟩,mem_filter.mpr ⟨mem_univ _, rfl⟩,rfl⟩

theorem card_allAt {k : ℕ} (hr : Regular H k) (X : Finset V) :
    #(allAt H X) = #X*k := by
  unfold allAt
  rw [← sum_card_fiberwise_eq_card_filter]
  change ∑ u ∈ X, localCount (univ : Finset (Dart H)) u = _
  simp [localReg hr]

theorem order {a k : ℕ} (hn : Fintype.card V = 2*a) (hr : Regular H k) :
    Fintype.card (Dart H) = 2*(a*k) := by
  simpa [allAt,hn,Nat.mul_assoc] using card_allAt hr univ


theorem cut (hh : Simple H) (X : Finset V) :
    edges matched (allAt H X) (allAt H Xᶜ) = edges H X Xᶜ := by
  unfold edges
  apply card_bij fun p _ => p.1.val
  · rintro ⟨p,q⟩ hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    have hq : q.val.1 ∈ Xᶜ := mem_allAt.mp (mem_product.mp hm).2
    change p.val.swap = q.val at he
    rw [← he] at hq
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_allAt.mp (mem_product.mp hm).1, hq⟩,p.property⟩
  · intro p hp q hq e
    have hp' : p.1.val.swap = p.2.val := (mem_filter.mp hp).2
    have hq' : q.1.val.swap = q.2.val := (mem_filter.mp hq).2
    exact Prod.ext (Subtype.ext e) (Subtype.ext (by rw [← hp', ← hq', e]))
  · rintro ⟨x,y⟩ hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    exact ⟨(⟨(x,y),he⟩,⟨(y,x),hh.2 _ _ he⟩),mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_allAt.mpr (mem_product.mp hm).1,
        mem_allAt.mpr (mem_product.mp hm).2⟩, rfl⟩,rfl⟩

theorem intact (hh : Simple H) (X : Finset V) :
    missing (cliqueComp H) (allAt H X) (allAt H Xᶜ) = edges H X Xᶜ := by
  rw [split hh,cut hh]
  have h : edges internal (allAt H X) (allAt H Xᶜ) = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    rintro ⟨p,q⟩ hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    change base p = base q at he
    exact mem_compl.mp (mem_allAt.mp (mem_product.mp hm).2)
      (he ▸ mem_allAt.mp (mem_product.mp hm).1)
  rw [h,zero_add]

omit [Fintype V] in
theorem simple : Simple (cliqueComp H) := by
  refine ⟨fun p hp => hp.1 rfl, fun p q h => ⟨Ne.symm h.1,?_⟩⟩
  intro he
  exact h.2 (by rw [← he, Prod.swap_swap])

theorem reg {a k : ℕ} (hh : Simple H) (hn : Fintype.card V = 2*a) (hr : Regular H k) :
    Regular (cliqueComp H) (2*(a*k)-k-1) := by
  intro p
  let q : Dart H := ⟨p.val.swap,hh.2 _ _ p.property⟩
  let A := (univ : Finset (Dart H)).filter fun x => base x = base p
  have hc : #A = k := localReg hr (base p)
  have hx : q ∉ A := by
    intro he
    have h : p.val.2 = p.val.1 := (mem_filter.mp he).2
    exact hh.1 _ (h ▸ p.property)
  have he : univ.filter (cliqueComp H p) = univ \ insert q A := by
    ext x
    rw [mem_filter,mem_sdiff,mem_insert,mem_filter]
    have h : p.val.swap ≠ x.val ↔ x ≠ q := by
      rw [ne_comm]
      exact not_congr (Subtype.ext_iff (a1 := x) (a2 := q)).symm
    simp only [cliqueComp,h,base,mem_univ,true_and,not_or]
    exact and_comm.trans (and_congr Iff.rfl ne_comm)
  rw [he,card_sdiff_of_subset (subset_univ _),card_insert_of_notMem hx,hc,card_univ,
    order hn hr,Nat.sub_sub]

theorem internals (S T : Finset (Dart H)) :
    edges internal S T = ∑ u, localCount S u * localCount T u := by
  apply Eq.trans (card_eq_sum_card_fiberwise (f := fun p => base p.1)
    (t := univ) (fun _ _ => mem_univ _))
  apply sum_congr rfl
  intro u _
  unfold localCount
  rw [← card_product]
  congr 1
  ext ⟨p,q⟩
  simp only [mem_filter,mem_product]
  unfold internal
  grind

theorem local_cover {k : ℕ} (hr : Regular H k) (S : Finset (Dart H)) (u : V) :
    localCount S u + localCount Sᶜ u = k := by
  rw [← localReg hr u,localCount,localCount,localCount, ← card_union_of_disjoint]
  · rw [← filter_union,union_compl]
  · exact disjoint_of_subset_left (filter_subset _ _) (disjoint_of_subset_right
      (filter_subset _ _) disjoint_compl_right)

theorem totals (S : Finset (Dart H)) : ∑ u, localCount S u = #S := by
  exact (card_eq_sum_card_fiberwise (f := base) (s := S) (t := univ)
    (fun _ _ => mem_univ _)).symm

theorem lost (S : Finset (Dart H)) (X : Finset V) :
    #(allAt H X \ S) = ∑ u ∈ X, localCount Sᶜ u := by
  refine Eq.trans ?_ (sum_card_fiberwise_eq_card_filter Sᶜ X base).symm
  congr 1
  ext p
  simp [and_comm]


private theorem local_bound (k x y a b : ℕ) (hk : 3 ≤ k) (ha : x+a = k)
    (hb : y+b = k) (ht : x+y ≤ k) (hy : y ≤ x) :
    2*a + 3*(x+y) ≤ x*y + 3*k := by
  by_cases hx : 2 ≤ x
  · have h := Nat.mul_le_mul_right y hx
    omega
  · have hx' : x = 0 ∨ x = 1 := by omega
    rcases hx' with rfl|rfl <;> simp <;> omega

def losses (S T : Finset (Dart H)) (X : Finset V) :=
  #(allAt H X \ S) + #(allAt H Xᶜ \ T)

theorem majority {k : ℕ} (hr : Regular H k) (hk : 3 ≤ k)
    (S T : Finset (Dart H)) (hd : Disjoint S T) :
    ∃ X : Finset V, 2*losses S T X + 3*(#S+#T) ≤
                    edges internal S T + 3*(Fintype.card V*k) := by
  let X := univ.filter fun u => localCount T u ≤ localCount S u
  let g (u : V) := if u ∈ X then localCount Sᶜ u else localCount Tᶜ u
  have hg : losses S T X = ∑ u, g u := by
    rw [losses,lost,lost,← sum_add_sum_compl X g]
    exact congrArg₂ (· + ·) (sum_congr rfl (fun i hi => by simp [g,hi]))
      (sum_congr rfl (fun i hi => by simp [g,mem_compl.mp hi]))
  refine ⟨X,?_⟩
  have he : Fintype.card V * k = ∑ _i : V, k := by simp
  rw [hg, ← totals S, ← totals T, internals,he,← sum_add_distrib,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro u _
  have ht : localCount S u + localCount T u ≤ k := by
    have h : localCount T u ≤ localCount Sᶜ u :=
      card_le_card (filter_subset_filter _ (subset_compl_iff_disjoint_right.mpr hd.symm))
    have := local_cover hr S u
    omega
  simp only [g,X,mem_filter,mem_univ,true_and]
  split
  · exact local_bound _ _ _ _ _ hk (local_cover hr S u) (local_cover hr T u) ht
      (by assumption)
  · rw [Nat.add_comm (localCount S u) _, Nat.mul_comm (localCount S u) _]
    exact local_bound _ _ _ _ _ hk (local_cover hr T u) (local_cover hr S u)
      (by omega) (by omega)

theorem costSum {k : ℕ} (hr : Regular H k)
    (S T : Finset (Dart H)) {X : Finset V} (a : ℕ) (ha : a ≤ #X) :
    ∃ Y : Finset V, #Y = a ∧ losses S T Y + a*k ≤ 2*losses S T X + #S := by
  obtain ⟨Y,hy,hc⟩ := exists_subset_card_eq ha
  refine ⟨Y,hc,?_⟩
  have hs : allAt H Y ⊆ allAt H X := fun p hp => mem_allAt.mpr (hy (mem_allAt.mp hp))
  have h₁ : #(allAt H Y \ S) ≤ #(allAt H X \ S) :=
    card_le_card (fun _ hp => mem_sdiff.mpr ⟨hs (mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2⟩)
  have h₂ : allAt H Yᶜ \ T ⊆ (allAt H Xᶜ \ T) ∪ (allAt H X \ allAt H Y) := by
    intro p hp
    simp only [mem_sdiff,mem_allAt,mem_compl,mem_union] at *
    tauto
  have h₃ := (card_le_card h₂).trans (card_union_le _ _)
  have h₄ : #(allAt H X) ≤ #(allAt H X \ S) + #S := card_le_card_sdiff_add_card
  have h₅ := card_le_card hs
  rw [card_sdiff_of_subset hs,card_allAt hr Y,hc] at h₃
  rw [card_allAt hr Y,hc] at h₅
  unfold losses
  omega

theorem balance {k a : ℕ} (hr : Regular H k) (hn : Fintype.card V = 2*a)
    (S T : Finset (Dart H)) (X : Finset V) :
    ∃ Y : Finset V, #Y = a ∧ losses S T Y + a*k ≤ 2*losses S T X + max #S #T := by
  by_cases h : a ≤ #X
  · obtain ⟨Y,hy,he⟩ := costSum hr S T a h
    exact ⟨Y,hy,by omega⟩
  · have h' : a ≤ #Xᶜ := by rw [card_compl,hn]; omega
    obtain ⟨Y,hy,he⟩ := costSum hr T S a h'
    refine ⟨Yᶜ,by rw [card_compl,hn,hy]; omega,?_⟩
    unfold losses at he ⊢
    rw [compl_compl] at he ⊢
    omega


theorem recover {a k M : ℕ} (hh : Simple H) (hr : Regular H k)
    (hk : 3 ≤ k) (hn : Fintype.card V = 2*a) (hm : M = a*k)
    (S T : Finset (Dart H)) (hd : Disjoint S T) :
    ∃ X : Finset V, #X = a ∧
      edges H X Xᶜ + M + 3*(#S+#T) ≤ missing (cliqueComp H) S T + 3*(2*M) + max #S #T := by
  obtain ⟨U,hu⟩ := majority hr hk S T hd
  obtain ⟨X,hx,hc⟩ := balance hr hn S T U
  refine ⟨X,hx,?_⟩
  have he := extLoss S T (allAt H X) (allAt H Xᶜ)
  rw [cut hh, Nat.add_assoc] at he
  change edges H X Xᶜ ≤ edges matched S T + losses S T X at he
  rw [hn,Nat.mul_assoc,← hm] at hu
  rw [← hm] at hc
  rw [split hh]
  omega

theorem numeric (M s t e q c : ℝ) (hm : 12 ≤ M)
    (hs : 0 < s) (ht : 0 < t) (hq : 0 ≤ q) (hn : s+t ≤ 2*M) (he : e+q = s*t)
    (hc : c+M+3*(s+t) ≤ q + 3*(2*M) + max M (max s t)) :
    c ≤ M * (M - e/Real.sqrt (s*t)) + 1/2 := by
  let z := Real.sqrt (s*t)
  let u := 2*M-s-t
  have hz : 0 < z := by unfold z; positivity
  have hz₂ : z^2 = s*t := Real.sq_sqrt (by positivity)
  have hl : z ≤ M := by
    have hp : 2*z ≤ s+t := le_of_sq_le_sq
      (by nlinarith only [hz₂,sq_nonneg (s-t)]) (by positivity)
    linarith
  have hu : 0 ≤ u := by unfold u; linarith
  have hu' : u ≤ 2*M := by unfold u; linarith
  have hsq : 3*u + (s-t)^2/8 ≤ M*(M-z) := by
    have hl₁ : 0 ≤ u*(2*M-u) := mul_nonneg hu (sub_nonneg.mpr hu')
    have hl₂ : 0 ≤ u*(M-12) := mul_nonneg hu (by linarith)
    unfold u at *
    nlinarith only [hz₂,hl₁,hl₂,sq_nonneg (M-z)]
  have hq' : q ≤ M*(z-e/z) := by
    have hx : z-e/z = q/z := by
      rw [sub_div' hz.ne',div_left_inj₀ hz.ne']
      linarith
    rw [hx, ← mul_div_assoc, le_div_iff₀ hz]
    nlinarith only [mul_le_mul_of_nonneg_right hl hq]
  change c ≤ M * (M - e/z) + 1/2
  unfold u at hsq
  rcases le_total (max s t) M with h|h
  · rw [max_eq_left h] at hc
    nlinarith only [hc,hsq,hq',sq_nonneg (s-t)]
  rw [max_eq_right h] at hc
  rcases le_total s t with h|h
  · rw [max_eq_right h] at hc
    nlinarith only [hc,hsq,hq',sq_nonneg (t-s-2),hn]
  · rw [max_eq_left h] at hc
    nlinarith only [hc,hsq,hq',sq_nonneg (s-t-2),hn]

omit [Fintype V] in
theorem total (G : Arc V) (S T : Finset V) :
    edges G S T + missing G S T = #S * #T := by
  rw [edges,missing,card_filter_add_card_filter_not,card_product]

end Clique

open Clique

/-- Majority in the dart cliques followed by balancing loses at most half a unit.
See `lem:cliqueLoss`. -/
theorem cliqueLoss (V : Type) [Fintype V] (H : Arc V) (hh : Simple H)
    (a k M : ℕ) (hn : Fintype.card V = 2*a) (hr : Regular H k)
    (hk : 3 ≤ k) (hm : M = a*k) (hm' : 12 ≤ M)
    (S T : Finset (Dart H)) (hs : S.Nonempty) (ht : T.Nonempty) (hd : Disjoint S T) :
    ∃ X : Finset V, #X = a ∧
      (edges H X Xᶜ : ℝ) ≤ (M:ℝ) * (M - density (cliqueComp H) S T) + 1/2 := by
  obtain ⟨X,hx,hc⟩ := recover hh hr hk hn hm S T hd
  have hst : #S + #T ≤ 2*M := by
    rw [← card_union_of_disjoint hd,hm,← order hn hr]
    exact card_le_univ _
  refine ⟨X,hx,?_⟩
  unfold density scale
  apply numeric _ _ _ _ (missing (cliqueComp H) S T) _
  · exact_mod_cast hm'
  · exact_mod_cast card_pos.mpr hs
  · exact_mod_cast card_pos.mpr ht
  · positivity
  · exact_mod_cast hst
  · exact_mod_cast total (cliqueComp H) S T
  · apply le_trans _ (add_le_add le_rfl (le_max_right _ _))
    exact_mod_cast hc


/-- The dense graph obtained by complementing matched dart cliques.
See `thm:cliqueThreshold`. -/
theorem cliqueThreshold (V : Type) [Fintype V] (H : Arc V) (hh : Simple H)
    (a k M B : ℕ) (hn : Fintype.card V = 2*a) (hr : Regular H k)
    (hk : 3 ≤ k) (hm : M = a*k) (hm' : 12 ≤ M) (hb : B ≤ M^2) :
    let G := cliqueComp H
    Fintype.card (Dart H) = 2*M ∧ Simple G ∧ Regular G (2*M-k-1) ∧
      (AtLeast G (M^2 - B) M ↔ Bisects H B) := by
  dsimp only
  have hpos : 0 < M := by omega
  have hl : 0 < (M:ℝ) := by exact_mod_cast hpos
  refine ⟨by rw [order hn hr,hm],Clique.simple,by rw [hm]; exact reg hh hn hr,?_⟩
  rw [squared _ _ _ _ hpos]
  constructor
  · rintro ⟨S,T,hs,ht,hd,h⟩
    obtain ⟨X,hX,hc⟩ := cliqueLoss V H hh a k M hn hr hk hm hm' S T hs ht hd
    refine ⟨X,by rw [hX,hn],?_⟩
    rw [div_le_iff₀ hl,Nat.cast_sub hb,Nat.cast_pow] at h
    have he : (edges H X Xᶜ : ℝ) < B + 1 := by linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast he)
  · rintro ⟨X,hX,hc⟩
    have hS : #(allAt H X) = M := by
      rw [card_allAt hr,hm,show #X = a by omega]
    have hT : #(allAt H Xᶜ) = M := by
      rw [card_allAt hr,hm,show #Xᶜ = a by rw [card_compl]; omega]
    have hd : Disjoint (allAt H X) (allAt H Xᶜ) :=
      disjoint_left.mpr fun _ hp hq => (mem_compl.mp (mem_allAt.mp hq)) (mem_allAt.mp hp)
    refine ⟨allAt H X,allAt H Xᶜ,card_pos.mp (by omega),card_pos.mp (by omega),hd,?_⟩
    have he := total (cliqueComp H) (allAt H X) (allAt H Xᶜ)
    rw [intact hh,hS,hT,← sq] at he
    rw [density,scale,hS,hT,← sq,Real.sqrt_sq hl.le]
    apply div_le_div_of_nonneg_right _ hl.le
    exact_mod_cast (show M^2 - B ≤ edges (cliqueComp H) (allAt H X) (allAt H Xᶜ) by omega)

end DisjointDensity
