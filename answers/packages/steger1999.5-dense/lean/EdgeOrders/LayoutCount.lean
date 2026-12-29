module

public import EdgeOrders.Defect
public import EdgeOrders.Terminal

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

namespace Pairing

variable {V : Type} [LinearOrder V] [ft : Fintype V] {j : V → ℕ} {q : ℕ}

section
omit ft [LinearOrder V]

private theorem relabelling (σ : Equiv.Perm (Point j)) (h : ∀ p, (σ p).1 = p.1) :
    ∃ f : ∀ v, Equiv.Perm (Fin (j v)), Equiv.sigmaCongrRight f = σ := by
  let f (v : V) (i : Fin (j v)) : Fin (j v) :=
    Fin.cast (congrArg j (h ⟨v,i⟩)) (σ ⟨v,i⟩).2
  have h1 (v : V) (i : Fin (j v)) : (⟨v,f v i⟩ : Point j) = σ ⟨v,i⟩ := by
    have hh (s : Point j) (he : s.1 = v) :
        (⟨v,Fin.cast (congrArg j he) s.2⟩ : Point j) = s := by
      subst v
      rfl
    exact hh _ (h ⟨v,i⟩)
  have h2 (v : V) : Function.Injective (f v) := by
    intro i k he
    have hs : σ ⟨v,i⟩ = σ ⟨v,k⟩ := by rw [← h1, ← h1, he]
    simpa using σ.injective hs
  refine ⟨fun v => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (h2 v)),?_⟩
  apply Equiv.ext
  rintro ⟨v,i⟩
  exact h1 v i

end

/-- Once the vertex labels are fixed, only permutations of points within
the vertices remain. -/
private theorem fixed_labels (S : Finset (Layout j q)) (L : Slot q → V)
    (hs : ∀ π ∈ S, label π = L) : (S.card:ℝ) ≤ degreeWeight j := by
  rcases S.eq_empty_or_nonempty with he|⟨ρ,hρ⟩
  · simp [he,(degreeWeight_pos j).le]
  let encode (f : ∀ v, Equiv.Perm (Fin (j v))) : Layout j q :=
    ρ.trans (Equiv.sigmaCongrRight f)
  have hu : S ⊆ univ.image encode := by
    intro π hπ
    have h (p : Point j) : ((ρ.symm.trans π) p).1 = p.1 := by
      change label π (ρ.symm p) = p.1
      rw [hs π hπ, ← hs ρ hρ]
      simp [label]
    obtain ⟨f,hf⟩ := relabelling _ h
    refine mem_image.mpr ⟨f, mem_univ _,?_⟩
    apply Equiv.ext
    intro z
    simp [encode,hf]
  have hb := (card_le_card hu).trans card_image_le
  rw [card_univ,Fintype.card_pi] at hb
  simp only [Fintype.card_perm,Fintype.card_fin] at hb
  unfold degreeWeight
  exact_mod_cast hb

/-- The smaller endpoint occupies the slot selected by the orientation bit. -/
private def slotLabels {I : Finset (V × V)} (β : Fin q ≃ ↥I) (s : Fin q → Bool)
    (x : Slot q) : V :=
  if x.2 = s x.1 then (β x.1).val.1 else (β x.1).val.2

omit ft in
private theorem labels_from_support {I : Finset (V × V)}
    (hc : I.card = q) (π : Layout j q) (he : support π = I) :
    ∃ (β : Fin q ≃ ↥I) (s : Fin q → Bool), label π = slotLabels β s := by
  let s (i : Fin q) : Bool := decide (label π (i,true) < label π (i,false))
  let g (i : Fin q) := link π (i, s i)
  have hi : I ⊆ univ.image g := by
    intro a ha
    rw [← he] at ha
    obtain ⟨ht,hl⟩ := mem_filter.mp ha
    obtain ⟨_,⟨i,b⟩,rfl⟩ := (arc_iff _ _).mp ht
    refine mem_image.mpr ⟨i, mem_univ _,?_⟩
    cases b
    · change label π (i,false) < label π (i,true) at hl
      simp [g,s,not_lt.mpr hl.le]
    change label π (i,true) < label π (i,false) at hl
    simp [g,s,hl]
  have hI : I = univ.image g := eq_of_subset_of_card_le hi
    (card_image_le.trans (by simp [hc]))
  let f : Fin q → ↥I := fun i => ⟨g i, by rw [hI]; exact mem_image_of_mem _ (mem_univ _)⟩
  have hf : Function.Surjective f := by
    rintro ⟨a,ha⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp (hi ha)
    exact ⟨i,rfl⟩
  let β : Fin q ≃ ↥I := Equiv.ofBijective f
    ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf,by simp [hc]⟩)
  refine ⟨β,s,?_⟩
  funext ⟨i,b⟩
  have hu : (β i).val = link π (i, s i) := rfl
  simp only [slotLabels,hu,link,mate]
  cases b <;> cases s i <;> rfl

theorem fixed_support (S : Finset (Layout j q)) (I : Finset (V × V)) (hc : I.card = q)
    (hs : ∀ π ∈ S, support π = I) :
    (S.card:ℝ) ≤ (q.factorial:ℝ) * 2^q * degreeWeight j := by
  let B := (Fin q ≃ ↥I) × (Fin q → Bool)
  let labels := univ.image (fun b : B => slotLabels b.1 b.2)
  have hl : Set.MapsTo (fun π : Layout j q => label π) S labels := by
    intro π hπ
    obtain ⟨β,s,he⟩ := labels_from_support hc π (hs π hπ)
    exact mem_image.mpr ⟨(β,s),mem_univ _,he.symm⟩
  have hb : labels.card ≤ q.factorial * 2^q := by
    refine card_image_le.trans_eq ?_
    have hq : Fintype.card (Fin q) = Fintype.card ↥I := by simp [hc]
    rw [card_univ, Fintype.card_prod, Fintype.card_equiv (Fintype.equivOfCardEq hq),
      Fintype.card_fun]
    simp
  rw [card_eq_sum_card_fiberwise hl, Nat.cast_sum]
  refine le_trans (sum_le_sum fun L _ =>
    fixed_labels _ L (fun _ h => (mem_filter.mp h).2)) ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (degreeWeight_pos _).le

theorem layouts_le (hj : ∑ v, j v = 2*q) (F : Finset (V × V) → ℝ) (hf : ∀ I, 0 ≤ F I) :
    (∑ π ∈ full j q, F (support π)) ≤
      (q.factorial:ℝ) * 2^q * degreeWeight j * ∑ I ∈ realizations j, F I := by
  have hi (π) (hπ : π ∈ full j q) : support π ∈ realizations j :=
    mem_filter.mpr ⟨mem_univ _,support_simple π,support_degree π (mem_filter.mp hπ).2 hj⟩
  rw [← sum_fiberwise_of_maps_to hi, mul_sum]
  refine sum_le_sum fun I hI => ?_
  obtain ⟨hs,hd⟩ := (mem_filter.mp hI).2
  have hc : I.card = q := by
    have h := degree_sum hs
    rw [hd,hj] at h
    omega
  let S := (full j q).filter (fun π => support π = I)
  calc
    _ = ∑ _ ∈ S, F I :=
      sum_congr rfl fun π hπ => congrArg F (mem_filter.mp hπ).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (fixed_support S I hc (fun _ h => (mem_filter.mp h).2))
        (hf _)

end Pairing

variable {V : Type} [LinearOrder V] [Fintype V]

/-- Weighted simple graph counts from two uses of a point exchange. -/
theorem weightedCount (j : V → ℕ) (q D : ℕ) (M η : ℝ)
    (hj : ∑ v, j v = 2*q) (hd : ∀ v, j v ≤ D)
    (hm : 0 < M) (hb : M + 2*D*(D+1:ℝ) ≤ 2*q) (hη : 0 ≤ η) :
    let U := ∑ v, (j v:ℝ)^2
    let A := ∑ v, ((j v:ℝ)^2 + (j v:ℝ)^3)
    pairings q / degreeWeight j * Real.exp (-A/(2*M) - η * (U^2/(2*M))) ≤
      ∑ I ∈ realizations j, Real.exp (-η * ∑ e ∈ I, ways I e) := by
  intro U A
  let F (I : Finset (V × V)) := Real.exp (-η * ∑ e ∈ I, ways I e)
  have hp := Pairing.weighted_layouts D M η hj hd hm hb hη
  have h := hp.trans (Pairing.layouts_le hj F (fun _ => (Real.exp_pos _).le))
  have hq : 0 < (q.factorial:ℝ) := by positivity
  have hw := degreeWeight_pos j
  apply le_of_mul_le_mul_left _ (show 0 < (q.factorial:ℝ) * 2^q * degreeWeight j by positivity)
  refine le_trans (le_of_eq ?_) h
  rw [(div_eq_iff (show (2:ℝ)^q ≠ 0 by positivity)).mp (pairing_factorial q)]
  unfold A U
  field_simp

end EdgeOrders
