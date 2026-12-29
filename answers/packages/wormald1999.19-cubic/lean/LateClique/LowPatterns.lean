module

public import LateClique.Encode
public import LateClique.Mixing

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {n L t b d i j W : ℕ} {ω : Drawing n L} {p : Slot L} {v : Fin n}

variable {χ ψ : Pattern L}
variable {r J : ℕ} {z ρ α : ℝ} {x : Fin n} {c : Bool}

variable {η R : ℝ}

def lowPatterns (n L b : ℕ) (η R : ℝ) :=
  univ.filter fun χ : Pattern L => (#(patterns b χ):ℝ) < R ∧ ∀ c, η*n ≤ tally χ (2*L) c

lemma low_count (hb : 0 < b) (hR : 0 ≤ R) (n L : ℕ) (η : ℝ) :
    (#(lowPatterns n L b η R):ℝ) ≤ ((2*b+1:ℕ):ℝ)^(L/b+1) * R := by
  let index (χ : Pattern L) (r : Block b L) : Fin (2*b+1) :=
    ⟨profile b χ r,Nat.lt_succ_of_le (profile_bound hb χ r)⟩
  have he : Fintype.card (Block b L → Fin (2*b+1)) =
      (2*b+1)^(L/b+1) := by simp [Block]
  have hh (χ : Pattern L) (hχ : χ ∈ lowPatterns n L b η R)
      (B : Finset (Pattern L)) (h : ∀ ψ ∈ B, index ψ = index χ) :
      ∑ _ ∈ B, (1:ℝ) ≤ R := by
    simp only [sum_const,nsmul_eq_mul,mul_one]
    refine le_trans ?_ (mem_filter.mp hχ).2.1.le
    apply Nat.cast_le.mpr
    exact card_le_card fun ψ hψ => mem_patterns.mpr (funext fun u =>
      congrArg Fin.val (congrFun (h ψ hψ) u))
  simpa only [sum_const,nsmul_eq_mul,mul_one,he,Nat.cast_pow] using
    sum_classes (lowPatterns n L b η R) index (fun _ => (1:ℝ)) hR hh

lemma low_prob (hw : MixingWindow n L d b r J ρ α η) (hb : 0 < b) (hR : 0 ≤ R) :
    blockMean d b (2*L) (fun ω : Drawing n L =>
      ∑ χ ∈ lowPatterns n L b η R, alignment χ (2*L) ω) ≤
      ((2*b+1:ℕ):ℝ)^(L/b+1) * R * exp (-(η*exp (-2*ρ*d)*α/16)*n) := by
  let f (χ : Pattern L) (ω : Drawing n L) := blockMass d b ω (2*L) * alignment χ (2*L) ω
  simp only [blockMean,mul_sum]
  rw [mean_sum _ f]
  refine le_trans (sum_le_sum (fun χ hχ => sparse_bound hw (mem_filter.mp hχ).2.2)) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (low_count hb hR _ _ _) (by positivity)

lemma reads_consistent (ω : Drawing n L) (S : Finset (Fin n)) :
    consistent (reads ω S) ω (2*L) := by
  intro p q _ _ h
  simp [reads,h]

lemma reads_tally (ω : Drawing n L) (S : Finset (Fin n)) :
    tally (reads ω S) (2*L) true = ∑ v ∈ S, countAt ω (2*L) v := by
  simp only [tally,countAt,earlier_all,reads,decide_eq_true_eq,card_filter]
  rw [sum_comm]
  simp [sum_ite_eq]

lemma complement_tally (ω : Drawing n L) (S : Finset (Fin n)) :
    tally (reads ω S) (2*L) false = tally (reads ω Sᶜ) (2*L) true := by
  simp [tally,reads]

lemma tallied_cap (hw : withinCap d ω (2*L)) (S : Finset (Fin n)) :
    tally (reads ω S) (2*L) true ≤ d * #S := by
  rw [reads_tally]
  refine le_trans (sum_le_sum (fun v (_ : v ∈ S) => hw v)) ?_
  simp [mul_comm]

lemma tallied_side (hw : withinCap d ω (2*L)) (S : Finset (Fin n))
    (hd : 2 ≤ d) (hS : η*n ≤ #S) (hskip : ((d*n-2*L:ℕ):ℝ) ≤ η*n) :
    η*n ≤ tally (reads ω S) (2*L) true := by
  have h₁ : d * #S ≤ tally (reads ω S) (2*L) true + (d*n-2*L) := by
    have he : d * #S + d * #Sᶜ = d*n := by
      rw [← mul_add,card_add_card_compl,Fintype.card_fin]
    have h₂ := tallied_cap hw Sᶜ
    rw [← complement_tally] at h₂
    have h₃ := tally_total (reads ω S) le_rfl
    omega
  have h₂ := (Nat.cast_le (α:=ℝ)).mpr h₁
  have h₃ := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ d by exact_mod_cast hd)
    (show 0 ≤ (#S:ℝ) by positivity)
  rw [Nat.cast_add,Nat.cast_mul] at h₂
  linarith

lemma cut_union (hw : withinCap d ω (2*L)) (hd : 2 ≤ d) (b : ℕ)
    (hskip : ((d*n-2*L:ℕ):ℝ) ≤ η*n) (R : ℝ) :
    indicator (emptyCut η) (pastGraph ω L) ≤
      (if highEvent b R ω then 1 else 0) +
      ∑ χ ∈ lowPatterns n L b η R, alignment χ (2*L) ω := by
  have ha (χ) (_ : χ ∈ lowPatterns n L b η R) := alignment_nonneg χ (2*L) ω
  have h₁ := sum_nonneg ha
  unfold indicator
  split
  · rename_i h
    obtain ⟨S,hS,hT,hs⟩ := h
    rw [Fintype.card_fin] at hS hT
    split
    · exact le_add_of_nonneg_right h₁
    rename_i he
    have hχ : reads ω S ∈ lowPatterns n L b η R := by
      refine mem_filter.mpr ⟨mem_univ _,lt_of_not_ge ?_,?_⟩
      · exact fun hh => he ⟨S,mem_filter.mpr ⟨mem_univ _,hh⟩,pairs_of_cut hs⟩
      intro c
      cases c
      · rw [complement_tally]
        refine tallied_side hw _ hd ?_ hskip
        simp only [card_compl] at hT ⊢
        exact hT
      exact tallied_side hw _ hd hS hskip
    rw [zero_add]
    refine le_trans ?_ (single_le_sum ha hχ)
    rw [alignment,ite_eq_left (reads_consistent _ _)]
  split <;> linarith

lemma block_cut (hd : 3 ≤ d) (hw : MixingWindow n L d b r J ρ α η) (hb : 0 < b)
    (hn : 0 < n) (hskip : ((d*n-2*L:ℕ):ℝ) ≤ η*n) {H : ℝ} (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hh : ((2:ℝ)^(d*n-2*L))^2 ≤ H^6 * R) :
    blockMean d b (2*L) (fun ω : Drawing n L => indicator (emptyCut η) (pastGraph ω L)) ≤
      ((2*b+1:ℕ):ℝ)^((L/b+1)*d) * H +
      ((2*b+1:ℕ):ℝ)^(L/b+1) * R * exp (-(η*exp (-2*ρ*d)*α/16)*n) := by
  refine le_trans (blockMean_mono d b _ (fun _ h => cut_union h (by omega) b hskip R)) ?_
  simp only [blockMean,mul_add,mean_add]
  exact add_le_add (high_event_bound hd hb hn hH hh) (low_prob hw hb hR)

end LateClique
