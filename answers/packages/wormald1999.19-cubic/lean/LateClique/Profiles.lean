module

public import LateClique.Shuffle

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {n L t b d i j W : ℕ} {ω : Drawing n L} {p : Slot L} {v : Fin n}

variable {χ ψ : Pattern L} {r : Block b L}

def profile (b : ℕ) (χ : Pattern L) (r : Block b L) :=
  #(univ.filter fun p => block b p = r ∧ χ p = true)

def patterns (b : ℕ) (χ : Pattern L) :=
  univ.filter fun ψ => profile b ψ = profile b χ

lemma profile_bound (hb : 0 < b) (χ : Pattern L) (r : Block b L) :
    profile b χ r ≤ 2*b :=
  (card_le_card (fun _ hp => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.1⟩)).trans (block_bound hb r)

@[simp] lemma mem_patterns : ψ ∈ patterns b χ ↔ profile b ψ = profile b χ := by simp [patterns]

@[simp] lemma self_patterns (b : ℕ) (χ : Pattern L) : χ ∈ patterns b χ := by simp

lemma patterns_eq (h : profile b ψ = profile b χ) : patterns b ψ = patterns b χ := by
  simp [patterns,h]

lemma patterns_pos (b : ℕ) (χ : Pattern L) : 0 < #(patterns b χ) :=
  card_pos.mpr ⟨χ,self_patterns _ _⟩

lemma shuffle_profile (e : Shuffle b L) (χ : Pattern L) :
    profile b (χ ∘ e.val) = profile b χ := by
  funext r
  simp only [profile,card_filter,Function.comp_apply]
  rw [← Equiv.sum_comp e.val (fun p => if block b p = r ∧ χ p = true then (1:ℕ) else 0)]
  simp only [e.property]

lemma closed_profile (h : profile b ψ = profile b χ)
    (r : Block b L) (c : Bool) :
    #(univ.filter fun p => block b p = r ∧ ψ p = c) =
      #(univ.filter fun p => block b p = r ∧ χ p = c) := by
  cases c
  · have hp := card_filter_add_card_filter_not (s := univ.filter (fun p => block b p = r))
      (fun p => ψ p = true)
    have hq := card_filter_add_card_filter_not (s := univ.filter (fun p => block b p = r))
      (fun p => χ p = true)
    simp only [filter_filter,Bool.not_eq_true] at hp hq
    have hh := congrFun h r
    unfold profile at hh
    omega
  exact congrFun h r

lemma shuffle_connect (h : profile b ψ = profile b χ) :
    ∃ e : Shuffle b L, ψ = χ ∘ e.val := by
  let F (ψ : Pattern L) (p : Slot L) := (block b p,ψ p)
  have hh (u : Block b L × Bool) : Fintype.card {p // F ψ p = u} =
      Fintype.card {p // F χ p = u} := by
    obtain ⟨r,c⟩ := u
    simpa only [Fintype.card_subtype,F,Prod.mk.injEq] using closed_profile h r c
  let eqv (u : Block b L × Bool) := Fintype.equivOfCardEq (hh u)
  let e := (Equiv.sigmaFiberEquiv (F ψ)).symm.trans
      ((Equiv.sigmaCongrRight eqv).trans (Equiv.sigmaFiberEquiv (F χ)))
  have he (p : Slot L) : F χ (e p) = F ψ p := (eqv (F ψ p) ⟨p,rfl⟩).property
  exact ⟨⟨e,fun p => congrArg Prod.fst (he p)⟩, funext fun p => (congrArg Prod.snd (he p)).symm⟩

lemma patterns_sum (e : Shuffle b L) (f : Pattern L → ℝ) (χ : Pattern L) :
    ∑ ψ ∈ patterns b χ, f (ψ ∘ e.val) = ∑ ψ ∈ patterns b χ, f ψ := by
  simp only [patterns,sum_filter]
  rw [← Equiv.sum_comp (e.action Bool) (fun ψ =>
    if profile b ψ = profile b χ then f ψ else 0)]
  apply sum_congr rfl
  intro ψ _
  rw [show e.action Bool ψ = ψ ∘ e.val by rfl,shuffle_profile]

lemma patterns_mean_same (h : ψ ∈ patterns b χ) (f : Pattern L → ℝ) :
    uniformMean (fun e : Shuffle b L => f (ψ ∘ e.val)) =
    uniformMean (fun e : Shuffle b L => f (χ ∘ e.val)) := by
  obtain ⟨e,rfl⟩ := shuffle_connect (mem_patterns.mp h)
  simp only [uniformMean]
  rw [← Equiv.sum_comp e.after (fun e => f (χ ∘ e.val))]
  rfl

lemma patterns_mean (b : ℕ) (χ : Pattern L) (f : Pattern L → ℝ) :
    (#(patterns b χ):ℝ) * uniformMean (fun e : Shuffle b L => f (χ ∘ e.val)) =
    ∑ ψ ∈ patterns b χ, f ψ := by
  have hh : ∑ ψ ∈ patterns b χ, uniformMean (fun e : Shuffle b L => f (ψ ∘ e.val)) =
      ∑ _ ∈ patterns b χ, uniformMean (fun e : Shuffle b L => f (χ ∘ e.val)) :=
    sum_congr rfl fun _ h => patterns_mean_same h _
  rw [sum_const,nsmul_eq_mul] at hh
  rw [← hh,← mean_sum _ (fun ψ (e : Shuffle b L) => f (ψ ∘ e.val))]
  simp only [patterns_sum,mean_const]

end LateClique
