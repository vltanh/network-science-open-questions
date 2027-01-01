module

public import CliqueSubdivisions.PivotStep
public import CliqueSubdivisions.BranchAverage

@[expose] public section

namespace CliqueSubdivisions.Pivot.Moment

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Arms Simplicity Bare Bare.Branch

variable {m n s D b : ℕ} {A : Finset (Fin n)} {E : EdgeSet n → Prop} {G : EdgeSet n → ℝ}

/-- Weight of the simple core word, restricted to cores admitting the event. -/
def observed (E : EdgeSet n → Prop) (G : EdgeSet n → ℝ) (A : Finset (Fin n))
    (v : Word A.card m) : ℝ :=
  if Eligible v then
    if internalEvent E A (readEdges A v) then G (readEdges A v) else 0
  else 0

lemma word_weight (E : EdgeSet n → Prop) (G : EdgeSet n → ℝ) (A : Finset (Fin n)) (m : ℕ) :
    (∑ v : Word A.card m, observed E G A v) =
      (m.factorial:ℝ) * 2^m * (∑ T ∈ legal A m, if internalEvent E A T then G T else 0) := by
  have ht (v : Word A.card m) (hv : v ∈ words A.card m) : readEdges A v ∈ legal A m :=
    (realized_eligible (read_realizes (mem_filter.mp hv).2.1)).mp (mem_filter.mp hv).2
  unfold observed
  rw [← sum_filter,← words,← sum_fiberwise_of_maps_to ht,mul_sum]
  apply sum_congr rfl
  intro T hT
  rw [sum_congr rfl (g := fun _ => if internalEvent E A T then G T else 0) (fun _ hv =>
    by rw [(mem_filter.mp hv).2]),sum_const,nsmul_eq_mul,realization_card hT]
  push_cast
  rfl

lemma legal_weight {C : ℝ} (h : ∀ v : Word A.card m,
    (∑ π : Shuffle m, observed E G A (v ∘ π.symm)) ≤
      (∑ π : Shuffle m, bit (Eligible (v ∘ π.symm))) * C) :
    (∑ T ∈ legal A m, if internalEvent E A T then G T else 0) ≤ (legal A m).card * C := by
  have hb := sum_le_sum (s := univ) (fun v _ => h v)
  rw [sum_shuffle (observed E G A),← sum_mul,sum_shuffle (fun v => bit (Eligible v)),
    mul_assoc] at hb
  have hr := le_of_mul_le_mul_left hb (show 0 < (Fintype.card (Shuffle m):ℝ) by positivity)
  have hw : (∑ v : Word A.card m, bit (Eligible v)) = ((words A.card m).card:ℝ) := by
    rw [mass_eq]
    rfl
  rw [word_weight,hw,total_words,mul_assoc _ _ C] at hr
  exact le_of_mul_le_mul_left hr (by positivity)

lemma bucket_weight (E : EdgeSet n → Prop) (hG : ∀ T, 0 ≤ G T)
    (hmon : ∀ T, G T ≤ G (within (verts T) T)) (S : EdgeSet n) :
    (∑ T ∈ bucket S, if E T then G T else 0) ≤
      ∑ T ∈ legal (verts S) (size S), if internalEvent E (verts S) T then G T else 0 := by
  have recover (T : EdgeSet n) (ht : T ∈ bucket S) :
      within (verts S) T ∪ outside (verts S) S = T := by
    have hh := (bucket_mem _ _).mp ht
    rw [← show outside (verts T) T = outside (verts S) S from congrArg (·.2.2) hh,
      ← show verts T = verts S from congrArg Prod.fst hh]
    exact split_graph _ _
  refine sum_le_sum_of_injOn (within (verts S)) ?_ ?_ ?_ ?_
  · intro T ht U hu he
    exact (recover T ht).symm.trans
      ((congrArg (· ∪ outside (verts S) S) he).trans (recover U hu))
  · intro U hu
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hu
    have he := (bucket_mem _ _).mp ht
    rw [← show verts T = verts S from congrArg Prod.fst he,
      ← show size T = size S from congrArg (·.2.1) he]
    exact within_legal T
  · intro T ht
    have ha : verts T = verts S := congrArg Prod.fst ((bucket_mem _ _).mp ht)
    by_cases he : E T
    · rw [ite_eq_left he,ite_eq_left (show internalEvent E (verts S) (within (verts S) T) from
        ⟨T,ha,rfl,he⟩),← ha]
      exact hmon T
    rw [ite_eq_right he]
    split
    · exact hG _
    exact le_rfl
  intro U _ _
  split
  · exact hG _
  exact le_rfl

/-- A shuffle bound for a nonnegative core weight under an event transfers to any law
constant on edge counts. The factor 16 bounds the cost of conditioning on simplicity. -/
lemma graph_weight {p : ℝ} (hp : 0 ≤ p)
    (w : EdgeSet n → ℝ) (hw : ∀ S, 0 ≤ w S) (hw₁ : ∑ S, w S = 1)
    (hc : ∀ S T, S.card = T.card → w S = w T)
    (hG : ∀ T, 0 ≤ G T) (hmon : ∀ T, G T ≤ G (within (verts T) T))
    (hs : ∀ S, E S → 32 ≤ coreSize S ∧ 160*coreCost S ≤ coreSize S)
    (h : ∀ (A : Finset (Fin n)) (m : ℕ) (v : Word A.card m) (S : EdgeSet n),
      E S → Records v S → avg (fun π => observed E G A (v ∘ π.symm)) ≤ p) :
    (∑ S, w S * (if E S then G S else 0)) ≤ 16*p := by
  have hav (A : Finset (Fin n)) (m : ℕ) (v : Word A.card m) :
      (∑ π : Shuffle m, observed E G A (v ∘ π.symm)) ≤
        (∑ π : Shuffle m, bit (Eligible (v ∘ π.symm))) * (16*p) := by
    by_cases hex : ∃ π : Shuffle m, wordEvent E A (v ∘ π.symm)
    · obtain ⟨π,hv,S,ha,ht,he⟩ := hex
      have hr : Realizes A (within A S) (v ∘ π.symm) := ht.symm ▸ read_realizes hv.1
      have hrec := records_of_shuffle ha hr hv
      have hl := h A m v S he hrec
      rw [avg,div_le_iff₀ (by positivity),mul_comm] at hl
      rw [← mul_assoc]
      exact hl.trans (mul_le_mul_of_nonneg_right
        (hrec.simple_volume (hs S he).1 (hs S he).2) hp)
    have hz (π : Shuffle m) : observed E G A (v ∘ π.symm) = 0 := by
      unfold observed
      split
      · rename_i hv
        exact ite_eq_right fun he => hex ⟨π,hv,he⟩
      rfl
    rw [sum_eq_zero fun π _ => hz π]
    exact mul_nonneg (sum_nonneg fun _ _ => bit_nonneg _) (by positivity)
  rw [average_charge hc]
  calc
    _ ≤ ∑ S, w S * (16*p) := by
      apply sum_le_sum
      intro S _
      apply mul_le_mul_of_nonneg_left _ (hw S)
      rw [div_le_iff₀ (bucket_pos S),bucket_total,mul_comm]
      exact (bucket_weight E hG hmon S).trans (legal_weight (hav _ _))
    _ = _ := by rw [← sum_mul,hw₁,one_mul]

end

end CliqueSubdivisions.Pivot.Moment
