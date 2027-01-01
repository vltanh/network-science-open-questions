module

public import CliqueSubdivisions.BranchCost
public import CliqueSubdivisions.ArmsGraph

@[expose] public section

namespace CliqueSubdivisions.Bare.Branch

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Arms Simplicity Pivot

variable {m n s B k : ℕ} {v : Word s m} {A : Finset (Fin n)} {S : EdgeSet n}

/-- A core edge set whose exterior can be completed to realize the event. -/
def internalEvent (E : EdgeSet n → Prop) (A : Finset (Fin n)) (T : EdgeSet n) :=
  ∃ S, verts S = A ∧ within A S = T ∧ E S

def wordEvent (E : EdgeSet n → Prop) (A : Finset (Fin n)) (v : Word A.card m) :=
  Eligible v ∧ internalEvent E A (readEdges A v)

variable {E : EdgeSet n → Prop} {C : ℝ}

/-- A simple graph with m edges has m! 2^m descriptions as a word. -/
lemma word_mass (E : EdgeSet n → Prop) (A : Finset (Fin n)) (m : ℕ) :
    (∑ v : Word A.card m, bit (wordEvent E A v)) =
      (m.factorial:ℝ) * 2^m * mass (legal A m) (internalEvent E A) := by
  have he (v : Word A.card m) :
      bit (wordEvent E A v) =
        if Eligible v then bit (internalEvent E A (readEdges A v)) else 0 := by
    by_cases hv : Eligible v <;> simp [wordEvent,bit,hv]
  have ht (v : Word A.card m) (hv : v ∈ words A.card m) : readEdges A v ∈ legal A m :=
    (realized_eligible (read_realizes (mem_filter.mp hv).2.1)).mp (mem_filter.mp hv).2
  simp_rw [he]
  rw [← sum_filter,← words,← sum_fiberwise_of_maps_to ht,← mass_eq,mul_sum]
  apply sum_congr rfl
  intro T hT
  rw [sum_congr rfl (g := fun _ => bit (internalEvent E A T)) (fun _ hv =>
    by rw [(mem_filter.mp hv).2]),sum_const,nsmul_eq_mul,realization_card hT]
  push_cast
  rfl

lemma legal_average (h : ∀ v : Word A.card m,
    (∑ π : Shuffle m, bit (wordEvent E A (v ∘ π.symm))) ≤
      (∑ π : Shuffle m, bit (Eligible (v ∘ π.symm))) * C) :
    mass (legal A m) (internalEvent E A) ≤ (legal A m).card * C := by
  have hb := sum_le_sum (s := univ) (fun v _ => h v)
  rw [sum_shuffle (fun v => bit (wordEvent E A v)),← sum_mul,sum_shuffle (fun v => bit (Eligible v)),
    mul_assoc] at hb
  have hr := le_of_mul_le_mul_left hb (show 0 < (Fintype.card (Shuffle m):ℝ) by positivity)
  have hw : (∑ v : Word A.card m, bit (Eligible v)) = ((words A.card m).card:ℝ) := by
    rw [mass_eq]
    rfl
  rw [word_mass,hw,total_words,mul_assoc _ _ C] at hr
  exact le_of_mul_le_mul_left hr (by positivity)

lemma bucket_internal (E : EdgeSet n → Prop) (S : EdgeSet n) :
    mass (bucket S) E ≤ mass (legal (verts S) (size S)) (internalEvent E (verts S)) := by
  have recover (T : EdgeSet n) (ht : T ∈ bucket S) :
      within (verts S) T ∪ outside (verts S) S = T := by
    have hh := (bucket_mem _ _).mp ht
    rw [← show outside (verts T) T = outside (verts S) S from congrArg (·.2.2) hh,
      ← show verts T = verts S from congrArg Prod.fst hh]
    exact split_graph _ _
  unfold mass
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (within (verts S))
  · intro T ht
    obtain ⟨ht,hE⟩ := mem_filter.mp ht
    have he := (bucket_mem _ _).mp ht
    have ha : verts T = verts S := congrArg Prod.fst he
    refine mem_filter.mpr ⟨?_,T,ha,rfl,hE⟩
    rw [← ha,← show size T = size S from congrArg (·.2.1) he]
    exact within_legal T
  intro T ht U hu he
  exact (recover T (mem_filter.mp ht).1).symm.trans
    ((congrArg (· ∪ outside (verts S) S) he).trans (recover U (mem_filter.mp hu).1))

/-- A conditional estimate over shuffles, relative to the simple words,
transfers to every law depending only on the total number of edges. -/
theorem graph_bound (w : EdgeSet n → ℝ) (hw : ∀ S, 0 ≤ w S) (hw₁ : ∑ S, w S = 1)
    (hc : ∀ S T, S.card = T.card → w S = w T)
    (h : ∀ (A : Finset (Fin n)) (m : ℕ) (v : Word A.card m),
      (∑ π : Shuffle m, bit (wordEvent E A (v ∘ π.symm))) ≤
        (∑ π : Shuffle m, bit (Eligible (v ∘ π.symm))) * C) :
    prob w E ≤ C := by
  rw [average_mass hc]
  calc
    _ ≤ ∑ S, w S * C := by
      apply sum_le_sum
      intro S _
      apply mul_le_mul_of_nonneg_left _ (hw S)
      rw [div_le_iff₀ (bucket_pos S),bucket_total,mul_comm]
      exact (bucket_internal E S).trans (legal_average (h _ _))
    _ = _ := by rw [← sum_mul,hw₁,one_mul]

/-- On a suitable degree list conditioning on a simple pairing costs a factor of at most 16.
A graph realizing the event supplies its degree statistics to the shuffle estimate. -/
theorem event_probability {p : ℝ} (hp : 0 ≤ p)
    (w : EdgeSet n → ℝ) (hw : ∀ S, 0 ≤ w S) (hw₁ : ∑ S, w S = 1)
    (hc : ∀ S T, S.card = T.card → w S = w T)
    (hs : ∀ S, E S → 32 ≤ coreSize S ∧ 160*coreCost S ≤ coreSize S)
    (h : ∀ (A : Finset (Fin n)) (m : ℕ) (v : Word A.card m) (S : EdgeSet n),
      E S → Records v S → avg (fun π => bit (wordEvent E A (v ∘ π.symm))) ≤ p) :
    prob w E ≤ 16*p := by
  refine graph_bound w hw hw₁ hc ?_
  intro A m v
  by_cases hex : ∃ π : Shuffle m, wordEvent E A (v ∘ π.symm)
  · obtain ⟨π,hv,S,ha,ht,he⟩ := hex
    have hr : Realizes A (within A S) (v ∘ π.symm) := ht.symm ▸ read_realizes hv.1
    have hrec := records_of_shuffle ha hr hv
    have hl := h A m v S he hrec
    rw [avg,div_le_iff₀ (by positivity),mul_comm] at hl
    rw [← mul_assoc]
    exact hl.trans (mul_le_mul_of_nonneg_right
      (hrec.simple_volume (hs S he).1 (hs S he).2) hp)
  rw [sum_eq_zero (fun π _ => bit_no fun he => hex ⟨π,he⟩)]
  exact mul_nonneg (sum_nonneg fun _ _ => bit_nonneg _) (by positivity)

end

end CliqueSubdivisions.Bare.Branch
