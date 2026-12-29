module

public import SparseColours.Loss

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {E : Type} [Fintype E] (b : E → Bool)

/-- An occurrence selected for deletion. -/
abbrev Selected := {e : E // b e = true}

lemma selected_sum (f : E → ℝ) :
    ∑ e, flag b e * f e = ∑ e : Selected b, f e.val := by
  simp only [flag,ite_mul,one_mul,zero_mul]
  rw [← sum_filter]
  exact sum_subtype _ (by simp) _

lemma selected_card : (Fintype.card E : ℝ)⁻¹ * (Fintype.card (Selected b) : ℝ) = rate b := by
  have h := selected_sum b (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul,card_univ] at h
  rw [rate,avg,h]

lemma select_avg (f : E → ℝ) :
    avg (fun e => flag b e * f e) = rate b * avg (fun e : Selected b => f e.val) := by
  by_cases hn : Nonempty (Selected b)
  · have := hn
    have hpos : (0:ℝ) < Fintype.card (Selected b) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hn)
    rw [avg,selected_sum,← selected_card,avg]
    field_simp
  · have h₀ : IsEmpty (Selected b) := not_nonempty_iff.mp hn
    simp only [avg,selected_sum,sum_of_isEmpty,mul_zero]

def bundle : {j : ℕ} → (Fin j → Selected b) → Multiset E
  | 0, _ => 0
  | _+1, ω => (ω 0).val ::ₘ bundle (Fin.tail ω)

omit [Fintype E] in
lemma bundle_cons {j : ℕ} (e : Selected b) (ω : Fin j → Selected b) :
    bundle b ((Fin.consEquiv (fun _ : Fin (j+1) => Selected b)) (e,ω)) =
      e.val ::ₘ bundle b ω := by
  simp [bundle]

omit [Fintype E] in
lemma bundle_size {j : ℕ} (ω : Fin j → Selected b) : (bundle b ω).card = j := by
  induction j with
  | zero => simp [bundle]
  | succ j ih => simp [bundle,ih]

omit [Fintype E] in
lemma bundle_hit {j : ℕ} (ω : Fin j → Selected b) : ∀ e ∈ bundle b ω, b e = true := by
  induction j with
  | zero => simp [bundle]
  | succ j ih =>
    intro e he
    rcases Multiset.mem_cons.mp he with rfl|hm
    · exact (ω 0).property
    · exact ih (Fin.tail ω) _ hm

lemma selection (L j : ℕ) (g : Multiset E → Multiset E → ℝ)
    (hg : ∀ s y, 0 ≤ g s y) :
    mass L (slice b j (fun x => g (removed b x) (rest b x))) ≤
      term (L * rate b) j * avg (fun ω : Fin j → Selected b =>
        mass L (fun y => g (bundle b ω) y)) := by
  induction j generalizing g with
  | zero =>
    simp only [bundle,avg_const,term_zero,one_mul]
    apply mass_le
    intro x
    unfold slice
    split
    · rename_i h
      simp only [rest_zero b h,Multiset.card_eq_zero.mp h,le_refl]
    · exact hg _ _
  | succ j ih =>
    have hp : 0 < (j+1:ℝ) := by positivity
    apply le_of_mul_le_mul_left _ hp
    refine (slice_mark' b L j (fun x => hg (removed b x) (rest b x))).trans ?_
    have h (x : Multiset E) :
        avg (fun e => flag b e * g (removed b (e ::ₘ x)) (rest b (e ::ₘ x))) =
          rate b * avg (fun e : Selected b => g (e.val ::ₘ removed b x) (rest b x)) := by
      rw [select_avg]
      congr 2
      funext e
      rw [(incident_step b e.property x).2.1,(incident_step b e.property x).2.2]
    simp only [h,slice_mul]
    rw [← mul_assoc,← mul_assoc,term_step,mul_assoc ((L:ℝ) * rate b)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (rate_nn b))
    refine (ih (fun s y => avg fun e : Selected b => g (e.val ::ₘ s) y)
      (fun s y => avg_nonneg fun e => hg _ _)).trans_eq ?_
    rw [avg_prepend (fun ω : Fin (j+1) → Selected b =>
      mass L (fun y => g (bundle b ω) y))]
    simp only [mass_avg,bundle_cons]
    rw [avg_comm]

omit [Fintype E] in
lemma no_rest_hits (x : Multiset E) : degree b (rest b x) = 0 := by
  simp [degree,removed,rest,Multiset.filter_filter]

lemma roots (L j : ℕ) (g : Multiset E → Multiset E → ℝ)
    (hg : ∀ s y, 0 ≤ g s y) :
    mass L (slice b j (fun x => g (removed b x) (rest b x))) ≤
      term (L * rate b) j * avg (fun ω : Fin j → Selected b =>
        mass L (slice b 0 (g (bundle b ω)))) := by
  have h := selection b L j (fun s => slice b 0 (g s)) (fun s => slice_nn b 0 (hg s))
  have hh (x : Multiset E) : slice b 0 (g (removed b x)) (rest b x) =
      g (removed b x) (rest b x) := by simp [slice,no_rest_hits]
  simp only [hh] at h
  exact h

end SparseColours.Occ
