module

public import LateClique.Profiles

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {n L t b d i j W : ℕ} {ω : Drawing n L} {p : Slot L} {v : Fin n}

variable {χ ψ : Pattern L} {r : Block b L}

def monochrome (χ : Pattern L) (a : Fin L) : Prop := χ (a,false) = χ (a,true)

def pairsOnly (χ : Pattern L) : Prop := ∀ a, monochrome χ a

def splice (χ ψ : Pattern L) : Pattern L := fun p => if p.2 then ψ p else χ p

def redPairs (b : ℕ) (χ : Pattern L) (r : Block b L) :=
  ∑ a : Fin L, if block b (a,false) = r ∧ χ (a,false) = true then 1 else 0

lemma splice_profile (χ : Pattern L) (h : pairsOnly ψ) (r : Block b L) :
    profile b (splice χ ψ) r = redPairs b χ r + redPairs b ψ r := by
  unfold profile
  rw [Finset.card_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,splice,Bool.false_eq_true,
    ite_true,ite_false,sum_add_distrib]
  rw [add_comm (redPairs b χ r)]
  unfold redPairs
  congr 1
  apply sum_congr rfl
  intro a _
  rw [← show ψ (a,false) = ψ (a,true) from h a]
  rfl

lemma pairs_profile (h : pairsOnly χ) (r : Block b L) :
    profile b χ r = 2*redPairs b χ r := by
  have he : splice χ χ = χ := by funext p; simp [splice]
  simpa only [he,two_mul] using splice_profile χ h r

def matched (b : ℕ) (χ : Pattern L) := (patterns b χ).filter pairsOnly

lemma splice_close {τ : Pattern L} (h : ψ ∈ matched b χ) (g : τ ∈ matched b χ) :
    splice ψ τ ∈ patterns b χ := by
  obtain ⟨hp,hq⟩ := mem_filter.mp h
  obtain ⟨gp,gq⟩ := mem_filter.mp g
  apply mem_patterns.mpr
  funext r
  have hh := congrFun (mem_patterns.mp hp) r
  have hg := congrFun (mem_patterns.mp gp) r
  rw [pairs_profile hq] at hh
  rw [pairs_profile gq] at hg
  rw [splice_profile _ gq]
  omega

lemma splice_inj {τ ξ : Pattern L} (h : pairsOnly χ) (g : pairsOnly ψ)
    (h' : pairsOnly τ) (g' : pairsOnly ξ) (he : splice χ ψ = splice τ ξ) :
    χ = τ ∧ ψ = ξ := by
  have hl (a) : χ (a,false) = τ (a,false) := congrFun he (a,false)
  have hr (a) : ψ (a,true) = ξ (a,true) := congrFun he (a,true)
  constructor
  · funext ⟨a,c⟩
    cases c
    · exact hl a
    exact (h a).symm.trans ((hl a).trans (h' a))
  funext ⟨a,c⟩
  cases c
  · exact (g a).trans ((hr a).trans (g' a).symm)
  exact hr a

lemma matched_bound (b : ℕ) (χ : Pattern L) : #(matched b χ)^2 ≤ #(patterns b χ) := by
  rw [sq,← card_product]
  apply card_le_card_of_injOn (fun q => splice q.1 q.2)
  · exact fun _ h => splice_close (mem_product.mp h).1 (mem_product.mp h).2
  intro _ h _ g he
  obtain ⟨h₁,h₂⟩ := mem_product.mp h
  obtain ⟨g₁,g₂⟩ := mem_product.mp g
  exact Prod.ext_iff.mpr (splice_inj (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
    (mem_filter.mp g₁).2 (mem_filter.mp g₂).2 he)

def matchChance (b : ℕ) (χ : Pattern L) :=
  uniformMean fun e : Shuffle b L => if pairsOnly (χ ∘ e.val) then (1:ℝ) else 0

lemma chance_eq (b : ℕ) (χ : Pattern L) :
    (#(patterns b χ):ℝ) * matchChance b χ = #(matched b χ) := by
  rw [matchChance,patterns_mean _ _ (fun ψ => if pairsOnly ψ then (1:ℝ) else 0)]
  simp [matched]

lemma chance_nonneg (b : ℕ) (χ : Pattern L) : 0 ≤ matchChance b χ :=
  mean_nonneg fun _ => by split <;> norm_num

lemma chance_squared (b : ℕ) (χ : Pattern L) :
    (#(patterns b χ):ℝ) * matchChance b χ ^ 2 ≤ 1 := by
  have hp : (0:ℝ) < #(patterns b χ) := by exact_mod_cast patterns_pos b χ
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc,← sq,← mul_pow,chance_eq,mul_one]
  exact_mod_cast matched_bound _ _

end LateClique
