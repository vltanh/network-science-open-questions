module

public import SparseColours.ShiftDefs
public import SparseColours.BoundedExponential
public import SparseColours.LeafStep

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Shift

open SparseColours.Occ

variable {V : Type} [Fintype V] {M t : ℕ}

/-- The initial vertex of this oriented occurrence has degree one in the entire word. -/
def spare (w : Fin M → Pair V) (i : Fin M) : Prop :=
  ∀ j, j ≠ i → incident (w i).val.1 (w j) ≠ true

/-- Eligible slots among the positions set aside for random placement. -/
def eligible (e : Fin t ↪ Fin M) (w : Fin M → Pair V) : Finset (Fin t) :=
  univ.filter fun i => spare w (e i)

@[simp] lemma mem_eligible {e : Fin t ↪ Fin M} {w : Fin M → Pair V} {i : Fin t} :
    i ∈ eligible e w ↔ spare w (e i) := by simp [eligible]

lemma distinct_starts {w : Fin M → Pair V} {i j : Fin M} (hi : spare w i)
    (he : (w i).val.1 = (w j).val.1) : i = j := by
  by_contra h
  exact hi j (Ne.symm h) ((incident_iff _ _).mpr (Or.inl he))

/-- Apart from the replacement itself, only the two endpoints of the new edge
can destroy eligible positions. -/
lemma lost (e : Fin t ↪ Fin M) (u v : Fin M → Pair V) (i : Fin M)
    (h : ∀ j, j ≠ i → u j = v j) :
    (eligible e u \ eligible e v).card ≤ 3 := by
  let S := eligible e u \ eligible e v
  let T := S.filter (fun k => e k = i)
  have hT : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro k hk l hl
    exact e.injective ((mem_filter.mp hk).2.trans (mem_filter.mp hl).2.symm)
  have hS : (S \ T).card ≤ (key (v i)).card := by
    apply card_le_card_of_injOn (fun k => (u (e k)).val.1)
    · intro k hk
      obtain ⟨hk,hk'⟩ := mem_sdiff.mp hk
      have hki : e k ≠ i := fun he => hk' (mem_filter.mpr ⟨hk,he⟩)
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hk
      have ha' := mem_eligible.mp ha
      have hb' : ¬ spare v (e k) := fun hh => hb (mem_eligible.mpr hh)
      by_contra hout
      apply hb'
      intro j hj
      rw [← h _ hki]
      by_cases he : j = i
      · subst j
        simpa [key,incident] using hout
      · rw [← h _ he]
        exact ha' j hj
    · intro k hk l _ he
      have hk' : k ∈ eligible e u := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hk).1).1
      exact e.injective (distinct_starts (mem_eligible.mp hk') he)
  have hc : (key (v i)).card = 2 := by simp [key,ends (v i)]
  change S.card ≤ 3
  have := card_le_card_sdiff_add_card (s:=S) (t:=T)
  omega

lemma changes (e : Fin t ↪ Fin M) :
    smallChanges (fun w : Fin M → Pair V => ((eligible e w).card : ℝ)) := by
  intro u v i h
  have step (u v : Fin M → Pair V) (h : ∀ j, j ≠ i → u j = v j) :
      (eligible e u).card ≤ 3 + (eligible e v).card :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_right (lost e u v i h) _)
  have h₁ : ((eligible e u).card:ℝ) ≤ 3 + (eligible e v).card := by exact_mod_cast step u v h
  have h₂ : ((eligible e v).card:ℝ) ≤ 3 + (eligible e u).card := by
    exact_mod_cast step v u (fun j hj => (h j hj).symm)
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

lemma avoid (hn : 2 ≤ Fintype.card V) (u : V) (m : ℕ) :
    avg (fun w : Fin m → Pair V =>
      if ∀ i, incident u (w i) ≠ true then (1:ℝ) else 0) = decay V ^ m := by
  have := pair_nonempty hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [avg_prepend]
    have he (a : Pair V) (w : Fin m → Pair V) :
        (if ∀ i, incident u ((Fin.consEquiv (fun _ : Fin (m+1) => Pair V)) (a,w) i) ≠ true
          then (1:ℝ) else 0) =
        (1 - flag (incident u) a) * (if ∀ i, incident u (w i) ≠ true then (1:ℝ) else 0) := by
      cases h : incident u a <;> simp [Fin.forall_fin_succ,Fin.consEquiv,flag,h]
    simp only [he,mul_avg,ih,avg_mul,avg_sub,avg_const]
    rw [← rate,incident_rate hn,pow_succ']
    rfl

lemma prob_spare (hn : 2 ≤ Fintype.card V) (i : Fin M) :
    avg (fun w : Fin M → Pair V => if spare w i then (1:ℝ) else 0) =
      decay V ^ (M-1) := by
  have := pair_nonempty hn
  cases M with
  | zero => exact Fin.elim0 i
  | succ m =>
    let π := Equiv.swap i 0
    have h (w : Fin (m+1) → Pair V) :
        spare (fun j => w (π.symm j)) i ↔ spare w 0 := by
      have h0 : π.symm i = 0 := by simp [π]
      constructor
      · intro hw j hj
        have hh := hw (π j) (fun h => hj ((π.symm_apply_eq.mpr h.symm).symm.trans h0))
        simpa only [h0,π.symm_apply_apply] using hh
      · intro hw j hj
        simp only [h0]
        exact hw (π.symm j) (fun h => hj (π.symm.injective (h.trans h0.symm)))
    rw [avg_equiv _ (Equiv.arrowCongr π (Equiv.refl (Pair V)))]
    change avg (fun w : Fin (m+1) → Pair V => if spare (fun j => w (π.symm j)) i then (1:ℝ) else 0) = _
    simp_rw [h]
    rw [avg_prepend]
    have he (a : Pair V) (w : Fin m → Pair V) :
        spare ((Fin.consEquiv (fun _ : Fin (m+1) => Pair V)) (a,w)) 0 ↔
          ∀ j, incident a.val.1 (w j) ≠ true := by
      simp [spare,Fin.forall_fin_succ,Fin.consEquiv]
    simp_rw [he,avoid hn]
    simp

lemma mean_count (hn : 2 ≤ Fintype.card V) (e : Fin t ↪ Fin M) :
    avg (fun w : Fin M → Pair V => ((eligible e w).card : ℝ)) =
      (t:ℝ) * decay V ^ (M-1) := by
  simp only [eligible,← sum_boole,avg_sum,prob_spare hn,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]

end SparseColours.Shift
