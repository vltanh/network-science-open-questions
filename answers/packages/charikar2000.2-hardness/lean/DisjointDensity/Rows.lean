module

public import DisjointDensity.Subcubic

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

namespace Rows

variable {V I : Type} [Fintype V] [Fintype I]
variable {H : Arc V} {J : Arc (Grid V I)}

omit [Fintype V] in
@[simp] theorem memWhole {X : Finset V} {p : Grid V I} :
    p ∈ whole I X ↔ p.1.1 ∈ X := by simp [whole]

omit [Fintype V] in
theorem size (X : Finset V) : #(whole I X) = #X * (Fintype.card I)^2 := by
  simp [whole,pow_two,mul_assoc]

def cuts (J : Arc (Grid V I)) (S : Finset (Grid V I)) :=
  (S ×ˢ Sᶜ).filter fun p => J p.1 p.2

theorem memCuts {S : Finset (Grid V I)} {p : Grid V I × Grid V I} :
    p ∈ cuts J S ↔ p.1 ∈ S ∧ p.2 ∉ S ∧ J p.1 p.2 := by
  simp only [cuts,mem_filter,mem_product,mem_compl,and_assoc]

def divided (S : Finset (Grid V I)) :=
  (univ : Finset (V × I)).filter fun r => (rowPart S r).Nonempty ∧ (rowPart Sᶜ r).Nonempty

def cross (J : Arc (Grid V I)) (S : Finset (Grid V I)) :=
  (cuts J S).filter fun p => p.1.1.1 ≠ p.2.1.1

theorem rowCost (hJ : RowData H J) (S : Finset (Grid V I)) :
    2 * #(divided S) + #(cross J S) ≤ edges J S Sᶜ := by
  let C := cuts J S
  let R := C.filter fun p => ¬ (p.1.1.1 ≠ p.2.1.1)
  have hp : #(cross J S) + #R = edges J S Sᶜ :=
    card_filter_add_card_filter_not (s := C) (fun p => p.1.1.1 ≠ p.2.1.1)
  have hgap : ∑ _r ∈ divided S, 2 ≤
      ∑ r ∈ divided S, #(R.filter fun p => p.1.1 = r) := by
    apply sum_le_sum
    intro r hr
    obtain ⟨hr₁,hr₂⟩ := (mem_filter.mp hr).2
    refine (hJ.2.1 S r hr₁ hr₂).trans (card_le_card ?_)
    intro p hp
    obtain ⟨hab,he⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hab
    obtain ⟨h₁,ha⟩ := mem_filter.mp h₁
    obtain ⟨h₂,hb⟩ := mem_filter.mp h₂
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨memCuts.mpr ⟨h₁,mem_compl.mp h₂,he⟩,fun hn =>
        hn (congrArg Prod.fst (ha.trans hb.symm))⟩,ha⟩
  rw [sum_const,smul_eq_mul, Nat.mul_comm] at hgap
  have hh := (sum_card_fiberwise_eq_card_filter R (divided S)
    (fun p => p.1.1)).trans_le (card_filter_le _ _)
  have he := hgap.trans hh
  omega

theorem agree {S : Finset (Grid V I)} {r : V × I} (hr : r ∉ divided S)
    {p q : Grid V I} (hp : p.1 = r) (hq : q.1 = r) (hs : p ∈ S) : q ∈ S := by
  by_contra h
  exact hr (mem_filter.mpr ⟨mem_univ _,
    ⟨p,mem_filter.mpr ⟨hs,hp⟩⟩,⟨q,mem_filter.mpr ⟨mem_compl.mpr h,hq⟩⟩⟩)

def chosen (S : Finset (Grid V I)) : Finset V :=
  univ.filter fun v => ∃ i, (v,i) ∉ divided S ∧ ∀ p, ((v,i),p) ∈ S

theorem sameSide (hJ : RowData H J) {S : Finset (Grid V I)}
    (h : #(divided S) + 2 * edges J S Sᶜ < Fintype.card I)
    (p : Grid V I) (hp : p.1 ∉ divided S) :
    p.1.1 ∈ chosen S ↔ p ∈ S := by
  refine ⟨?_, fun hs => mem_filter.mpr ⟨mem_univ _,p.1.2,
    hp,fun _ => agree hp rfl rfl hs⟩⟩
  rintro h₁
  obtain ⟨i,_,hi⟩ := (mem_filter.mp h₁).2
  by_contra hs
  let A := (divided S).image Prod.snd
  let B := (cuts J S).image (fun e => e.1.1.2)
  let C := (cuts J S).image (fun e => e.2.1.2)
  have hcov : (univ : Finset I) ⊆ A ∪ (B ∪ C) := by
    intro j _
    by_cases hj : (p.1.1,j) ∈ divided S
    · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨_,hj,rfl⟩))
    apply mem_union.mpr
    right
    by_cases hx : ∀ z, ((p.1.1,j),z) ∈ S
    · have hne : j ≠ p.1.2 := fun he => hs (by simpa [he] using hx p.2)
      obtain ⟨x,y,he⟩ := hJ.2.2.1 _ _ _ hne
      have hy : (p.1,y) ∉ S := fun h => hs (agree (p := (p.1,y)) hp rfl rfl h)
      exact mem_union.mpr (Or.inl (mem_image.mpr
        ⟨(((p.1.1,j),x),(p.1,y)),memCuts.mpr ⟨hx _,hy,he⟩,rfl⟩))
    · have hne : i ≠ j := fun he => hx (he ▸ hi)
      obtain ⟨x,y,he⟩ := hJ.2.2.1 _ _ _ hne
      have hy : ((p.1.1,j),y) ∉ S := fun hy => hx (fun z => agree hj rfl rfl hy)
      exact mem_union.mpr (Or.inr (mem_image.mpr
        ⟨(((p.1.1,i),x),((p.1.1,j),y)),memCuts.mpr ⟨hi _,hy,he⟩,rfl⟩))
  have ha : #A ≤ #(divided S) := card_image_le
  have hb : #B ≤ edges J S Sᶜ := card_image_le
  have hc : #C ≤ edges J S Sᶜ := card_image_le
  have h' := (card_le_card hcov).trans (card_union_le _ _)
  rw [card_univ] at h'
  have := card_union_le B C
  omega


def outside (J : Arc (Grid V I)) (X : Finset V) :=
  ((whole I X) ×ˢ (whole I Xᶜ)).filter fun p => J p.1 p.2

def charge (S : Finset (Grid V I)) (e : Grid V I × Grid V I) :=
  if e.1 ∈ S then e.2.1 else e.1.1

theorem cost (hJ : RowData H J) {S : Finset (Grid V I)}
    (h : #(divided S) + 2 * edges J S Sᶜ < Fintype.card I) :
    2 * edges H (chosen S) (chosen S)ᶜ + #(divided S) ≤ edges J S Sᶜ := by
  let X := chosen S
  have hE (e) (he : e ∈ outside J X) :
      e.1.1.1 ∈ X ∧ e.2.1.1 ∉ X ∧ J e.1 e.2 ∧ e.1.1.1 ≠ e.2.1.1 := by
    obtain ⟨hm,hj⟩ := mem_filter.mp he
    have h₁ := memWhole.mp (mem_product.mp hm).1
    have h₂ := mem_compl.mp (memWhole.mp (mem_product.mp hm).2)
    exact ⟨h₁,h₂,hj,fun eq => h₂ (eq ▸ h₁)⟩
  have hi : #(outside J X \ cross J S) ≤ #(divided S) := by
    apply card_le_card_of_injOn (charge S)
    · intro p hp
      obtain ⟨he,hf⟩ := mem_sdiff.mp hp
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hE p he
      unfold charge
      split
      · rename_i hs
        by_contra hr
        exact hf (mem_filter.mpr ⟨memCuts.mpr
          ⟨hs,fun ht => h₂ ((sameSide hJ h _ hr).mpr ht),h₃⟩,h₄⟩)
      · rename_i hs
        by_contra hr
        exact hs ((sameSide hJ h _ hr).mp h₁)
    · intro p hp q hq he
      obtain ⟨hp₁,hp₂,hp₃,hp₄⟩ := hE p (mem_sdiff.mp hp).1
      obtain ⟨hq₁,hq₂,hq₃,hq₄⟩ := hE q (mem_sdiff.mp hq).1
      unfold charge at he
      split at he <;> split at he
      · obtain ⟨e₁,e₂⟩ := hJ.2.2.2.1 _ _ _ _ (hJ.1.2 _ _ hp₃) (hJ.1.2 _ _ hq₃)
          hp₄.symm hq₄.symm he
        exact Prod.ext e₂ e₁
      · exact False.elim (hp₂ (he.symm ▸ hq₁))
      · exact False.elim (hq₂ (he ▸ hp₁))
      · obtain ⟨e₁,e₂⟩ := hJ.2.2.2.1 _ _ _ _ hp₃ hq₃ hp₄ hq₄ he
        exact Prod.ext e₁ e₂
  have hcard : #(outside J X) ≤ #(outside J X \ cross J S) + #(cross J S) :=
    card_le_card_sdiff_add_card
  have hcost : #(outside J X) = 2 * edges H (chosen S) (chosen S)ᶜ := hJ.2.2.2.2 X
  have hl := rowCost hJ S
  omega

theorem diff (hJ : RowData H J) {S : Finset (Grid V I)}
    (h : #(divided S) + 2 * edges J S Sᶜ < Fintype.card I) :
    #(whole I (chosen S) \ S) ≤ #(divided S)*Fintype.card I ∧
    #(S \ whole I (chosen S)) ≤ #(divided S)*Fintype.card I := by
  have h₁ : #(divided S) * Fintype.card I = #((divided S) ×ˢ (univ : Finset I)) := by simp
  rw [h₁]
  constructor <;> apply card_le_card <;> intro p hp <;> apply mem_product.mpr <;>
    refine ⟨?_,mem_univ _⟩ <;> by_contra hf
  · exact (mem_sdiff.mp hp).2 ((sameSide hJ h p hf).mp (memWhole.mp (mem_sdiff.mp hp).1))
  · exact (mem_sdiff.mp hp).2 (memWhole.mpr ((sameSide hJ h p hf).mpr (mem_sdiff.mp hp).1))

theorem arithmetic (a B m M b x s t : ℕ) (hm : 5*B < m) (hM : M = a*m^2)
    (hb : b ≤ B) (hst : s+t = 2*M) (hd : M^2 ≤ s*t + 4*B)
    (h₁ : x*m^2 ≤ b*m+s) (h₂ : s ≤ b*m+x*m^2) : x = a := by
  have hsmall : b*m + 2*B < m^2 := by
    have h₃ := Nat.mul_le_mul_right m hb
    have h₄ : B ≤ B*m := Nat.le_mul_of_pos_right B (by omega)
    have h₅ := Nat.mul_lt_mul_of_pos_right hm (show 0 < m by omega)
    nlinarith
  have hh : s ≤ M + 2*B ∧ M ≤ s + 2*B := by
    have he := congrArg (s * ·) hst
    have hs : B ≤ B^2 := Nat.le_self_pow (by decide) _
    constructor
    · by_contra! h
      nlinarith only [he,hd,hs,h,Nat.mul_lt_mul_of_pos_left h (show 0 < s by omega),
        Nat.mul_le_mul_left (M+2*B) h.le]
    · by_contra! h
      nlinarith only [he,hd,hs,Nat.mul_lt_mul_of_pos_left h (show 0 < M by omega),h,
        Nat.mul_le_mul_left (s+2*B) h.le]
  rcases lt_trichotomy x a with h|h|h
  · have h' := Nat.mul_le_mul_right (m^2) (Nat.succ_le_iff.mpr h)
    rw [Nat.succ_mul] at h'
    omega
  · exact h
  · have h' := Nat.mul_le_mul_right (m^2) (Nat.succ_le_iff.mpr h)
    rw [Nat.succ_mul] at h'
    omega


theorem same {S T : Finset (Grid V I)} (hd : Disjoint S T)
    (he : #S + #T = Fintype.card (Grid V I)) : T = Sᶜ := by
  have hs := subset_compl_iff_disjoint_right.mpr hd.symm
  exact eq_of_subset_of_card_le hs (by rw [card_compl]; omega)

theorem uncut (hJ : RowData H J) {S : Finset (Grid V I)}
    (h : #(divided S) + 2 * edges J S Sᶜ < Fintype.card I)
    (hd : #(divided S) = 0) : S = whole I (chosen S) := by
  ext p
  exact (sameSide hJ h p (by simp [card_eq_zero.mp hd])).symm.trans memWhole.symm

theorem whole_compl (I : Type) [Fintype I] (X : Finset V) : (whole I X)ᶜ = whole I Xᶜ := by
  ext p
  simp

theorem connected (hJ : RowData H J) (hi : 0 < Fintype.card I) (hh : Connected H) :
    Connected J := by
  intro S hs ht
  have ht' : (Sᶜ : Finset (Grid V I)).Nonempty := by
    obtain ⟨y,hy⟩ := ht
    exact ⟨y,mem_compl.mpr ((@mem_compl _ S _ (Classical.typeDecidableEq _) y).mp hy)⟩
  by_contra he
  have hc : edges J S Sᶜ = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hm,hp⟩ := mem_filter.mp hp
    exact he ⟨p.1,(mem_product.mp hm).1,p.2,
      (@mem_compl _ S _ (Classical.typeDecidableEq _) _).mpr
        (mem_compl.mp (mem_product.mp hm).2),hp⟩
  have h := rowCost hJ S
  have hf := uncut hJ (S := S) (by omega) (by omega)
  let X := chosen S
  change S = whole I X at hf
  rw [hf,whole_compl] at hc ht'
  rw [hf] at hs
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := ht'
  obtain ⟨v,hv,w,hw,ha⟩ := hh X ⟨_,memWhole.mp hx⟩ ⟨_,memWhole.mp hy⟩
  have hp : 0 < edges H X Xᶜ :=
    card_pos.mpr ⟨(v,w),mem_filter.mpr ⟨mem_product.mpr ⟨hv,hw⟩,ha⟩⟩
  rw [hJ.2.2.2.2] at hc
  omega

theorem order {a m M : ℕ} (hn : Fintype.card V = 2*a) (hw : Fintype.card I = m)
    (hM : M = a*m^2) : Fintype.card (Grid V I) = 2*M := by
  simp only [Grid,Fintype.card_prod,hn,hw,hM]
  ring

theorem large {a B m M : ℕ} (ha : 1 ≤ a) (hm : 5*B < m) (hM : M = a*m^2) :
    4*B < M := by
  have h : m ≤ m^2 := Nat.le_self_pow (by decide) _
  have h' := Nat.le_mul_of_pos_left (m^2) ha
  omega

end Rows

open Rows

/-- A high-scoring pair yields a bisection of cost at most the budget.
At equality the pair consists of whole blocks. See `lem:rowRound`. -/
theorem rowRound (V I : Type) [Fintype V] [Fintype I]
    (H : Arc V) (J : Arc (Grid V I)) (hJ : RowData H J)
    (a B m M : ℕ) (ha : 1 ≤ a) (hn : Fintype.card V = 2*a)
    (hw : Fintype.card I = m) (hm : 5*B < m) (hM : M = a*m^2)
    (S T : Finset (Grid V I)) (hs : S.Nonempty) (ht : T.Nonempty)
    (hd : Disjoint S T) (h : Meets M B (density (nonedges J) S T)) :
    ∃ X : Finset V, #X = a ∧ edges H X Xᶜ ≤ B ∧
      (edges H X Xᶜ = B → S = whole I X ∧ T = whole I Xᶜ) := by
  have ho := Rows.order hn hw hM
  have hle : #S + #T ≤ 2*M := by
    rw [← card_union_of_disjoint hd, ← ho]
    exact card_le_univ _
  obtain ⟨he,hq,hr⟩ := deficit _ _ _ _ _ _ (card_pos.mpr hs) (card_pos.mpr ht)
    hle (Clique.total (nonedges J) S T) (large ha hm hM) h
  have hq' : missing (nonedges J) S T = edges J S T := Subcubic.complement J hd
  rw [hq'] at hq
  have hts := same hd (he.trans ho.symm)
  subst T
  let X := chosen S
  have hcost := rowCost hJ S
  have hlo : #(divided S) + 2 * edges J S Sᶜ < Fintype.card I := by omega
  have hc := Rows.cost hJ hlo
  have hx : #X = a := by
    apply arithmetic a B m M #(divided S) _ _ _ hm hM (by omega) he hr
    · have hh := (diff hJ hlo).1
      have hh' : #(whole I X) ≤ #(whole I X \ S) + #S := card_le_card_sdiff_add_card
      rw [size,hw] at hh'
      rw [hw] at hh
      exact hh'.trans (Nat.add_le_add_right hh _)
    · have hh := (diff hJ hlo).2
      have hh' : #S ≤ #(S \ whole I X) + #(whole I X) := card_le_card_sdiff_add_card
      rw [size,hw] at hh'
      rw [hw] at hh
      exact hh'.trans (Nat.add_le_add_right hh _)
  change 2 * edges H X Xᶜ + _ ≤ _ at hc
  refine ⟨X,hx,by omega,fun heq => ?_⟩
  have hu : S = whole I X := uncut hJ hlo (by omega)
  exact ⟨hu,by rw [hu,whole_compl]⟩


theorem complementDegree {W : Type} [Fintype W] {J : Arc W} {k : ℕ}
    (h : Simple J) (hr : Regular J k) :
    Simple (nonedges J) ∧ Regular (nonedges J) (Fintype.card W-k-1) ∧
    nonedges (nonedges J) = J := by
  refine ⟨⟨fun x e => e.1 rfl,fun x y e => ⟨e.1.symm,fun hy => e.2 (h.2 _ _ hy)⟩⟩,?_,?_⟩
  · intro x
    have hs : univ.filter (nonedges J x) = univ \ insert x (univ.filter (J x)) := by
      ext y
      rw [mem_filter,mem_sdiff,mem_insert,mem_filter]
      simp [nonedges,ne_comm]
    rw [hs,card_sdiff_of_subset (subset_univ _),card_insert_of_notMem (by simp [h.1 x]),
      card_univ,hr x,Nat.sub_sub]
  · funext x y
    by_cases he : x = y
    · subst y
      simp [nonedges,h.1]
    · simp [nonedges,he]

/-- Fixed complement degree and a bipartite graph of missing edges.
See `thm:rowGap`. -/
theorem rowGap (V I : Type) [Fintype V] [Fintype I]
    (H : Arc V) (J : Arc (Grid V I)) (hJ : RowData H J)
    (a B m M : ℕ) (ha : 1 ≤ a) (hn : Fintype.card V = 2*a)
    (hw : Fintype.card I = m) (hm : 5*B < m) (hM : M = a*m^2)
    (k : ℕ) (hr : Regular J k) (hp : Bipartite J) :
    let G := nonedges J
    Fintype.card (Grid V I) = 2*M ∧ Simple G ∧ Regular G (2*M-k-1) ∧
      Bipartite (nonedges G) ∧ (AtLeast G (M^2 - 2*B) M ↔ Bisects H B) := by
  dsimp only
  have ho := Rows.order hn hw hM
  obtain ⟨h₁,h₂,h₃⟩ := complementDegree hJ.1 hr
  rw [ho] at h₂
  have hl := large ha hm hM
  have hpos : 0 < M := by omega
  have hb : 2*B ≤ M^2 := by
    have hu : M ≤ M^2 := Nat.le_self_pow (by decide) _
    omega
  refine ⟨ho,h₁,h₂,h₃.symm ▸ hp,?_⟩
  rw [test_iff _ _ _ hpos hb]
  constructor
  · rintro ⟨S,T,hs,ht,hd,h⟩
    obtain ⟨X,hx,hc,_⟩ := rowRound V I H J hJ a B m M ha hn hw hm hM S T hs ht hd h
    exact ⟨X,by omega,hc⟩
  · rintro ⟨X,hx,hc⟩
    have hs : #(whole I X) = M := by rw [size,hw,hM,show #X = a by omega]
    have ht : #(whole I Xᶜ) = M := by
      rw [size,hw,hM,show #Xᶜ = a by rw [card_compl,hn];omega]
    have hd : Disjoint (whole I X) (whole I Xᶜ) := by
      rw [← whole_compl]; exact disjoint_compl_right
    refine ⟨whole I X,whole I Xᶜ,card_pos.mp (by omega),card_pos.mp (by omega),hd,?_⟩
    have he := Clique.total (nonedges J) (whole I X) (whole I Xᶜ)
    have hq : missing (nonedges J) (whole I X) (whole I Xᶜ) =
        edges J (whole I X) (whole I Xᶜ) := Subcubic.complement J hd
    rw [hq,hJ.2.2.2.2,hs,ht,← sq] at he
    have hu : M^2 ≤ 2*B + edges (nonedges J) (whole I X) (whole I Xᶜ) := by omega
    have hl' : (0:ℝ) < M := by exact_mod_cast hpos
    unfold Meets density scale
    rw [hs,ht,Real.sqrt_mul_self hl'.le,mul_div_cancel₀ _ hl'.ne']
    exact_mod_cast hu

end DisjointDensity
