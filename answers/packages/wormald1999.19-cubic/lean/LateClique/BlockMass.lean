module

public import LateClique.Updates

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {n L t b d i j W : ℕ} {ω : Drawing n L} {p : Slot L} {v : Fin n}


/-- Density against independent uniform vertex draws for time-block sampling. -/
def blockFactor (d b : ℕ) (ω : Drawing n L) (t : ℕ) : ℝ :=
  n / (#(available d ω (start b t)):ℝ)

def blockMass (d b : ℕ) (ω : Drawing n L) (t : ℕ) : ℝ :=
  if withinCap d ω t then ∏ p ∈ earlier L t, blockFactor d b ω (position p) else 0

lemma blockMass_nonneg (d b : ℕ) (ω : Drawing n L) (t : ℕ) : 0 ≤ blockMass d b ω t := by
  unfold blockMass
  split
  · exact prod_nonneg fun _ _ => by unfold blockFactor; positivity
  exact le_rfl

@[simp] lemma blockMass_zero (d b : ℕ) (ω : Drawing n L) : blockMass d b ω 0 = 1 := by
  simp [blockMass]

lemma agree.blockMass_eq {ω' : Drawing n L} (h : agree ω ω' t) (d b : ℕ) :
    blockMass d b ω t = blockMass d b ω' t := by
  rw [blockMass,blockMass,h.cap]
  split
  · apply prod_congr rfl
    intro p hp
    have hh := h.mono ((start_le b (position p)).trans (mem_earlier.mp hp).le)
    rw [blockFactor,blockFactor,hh.available]
  rfl

lemma agree.blockFactor_eq {ω' : Drawing n L} (h : agree ω ω' t) (d b : ℕ) :
    blockFactor d b ω t = blockFactor d b ω' t := by
  rw [blockFactor,blockFactor,(h.mono (start_le b t)).available]

lemma blockMass_succ (d b : ℕ) (ω : Drawing n L) (hp : position p = t) :
    blockMass d b ω (t+1) = blockMass d b ω t *
      (if ω p ∈ available d ω t then blockFactor d b ω t else 0) := by
  rw [blockMass,blockMass,cap_succ hp,earlier_succ hp,prod_insert (by simp [hp]),hp]
  split_ifs <;> simp_all [mul_comm]

lemma blockMass_update (d b : ℕ) (ω : Drawing n L) (hp : position p = t) (x : Fin n) :
    blockMass d b (Function.update ω p x) (t+1) = blockMass d b ω t *
      (if x ∈ available d ω t then blockFactor d b ω t else 0) := by
  have h := update_agree ω p x
  rw [hp] at h
  rw [blockMass_succ _ _ _ hp,h.blockMass_eq,h.blockFactor_eq,h.available,Function.update_self]

def blockMean (d b t : ℕ) (f : Drawing n L → ℝ) :=
  uniformMean fun ω => blockMass d b ω t * f ω

lemma blockMean_step (hn : 0 < n) (hp : position p = t)
    (f g : Drawing n L → ℝ) (hg : ∀ ω, 0 ≤ g ω)
    (h : ∀ ω, withinCap d ω t →
      ∑ x ∈ available d ω t, f (Function.update ω p x) ≤
        (#(available d ω (start b t)):ℝ) * g ω) :
    blockMean d b (t+1) f ≤ blockMean d b t g := by
  unfold blockMean
  rw [uniform_update hn p]
  apply mean_mono
  intro ω
  simp only [uniformMean,Fintype.card_fin,blockMass_update _ _ _ hp,mul_assoc,ite_mul,zero_mul,
    ← mul_sum,sum_ite_mem,univ_inter]
  by_cases hc : withinCap d ω t
  · apply (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (blockMass_nonneg _ _ _ _)
    rw [blockFactor]
    refine (mul_le_mul_of_nonneg_left (h ω hc) (by positivity :
      (0:ℝ) ≤ n / (#(available d ω (start b t)):ℝ))).trans ?_
    by_cases hz : (#(available d ω (start b t)):ℝ) = 0
    · simp only [hz,div_zero,zero_mul]
      exact mul_nonneg (hg _) (by positivity)
    rw [← mul_assoc,div_mul_cancel₀ _ hz,mul_comm]
  simp [blockMass,hc]

lemma blockMean_one (d b : ℕ) (hn : 0 < n) (ht : t ≤ 2*L) :
    blockMean d b t (fun _ : Drawing n L => 1) ≤ 1 := by
  induction t with
  | zero =>
    let : NeZero n := ⟨hn.ne'⟩
    simp only [blockMean,blockMass_zero,mul_one,mean_const,le_refl]
  | succ t ih =>
    obtain ⟨p,hp⟩ := pos_exists ht
    refine le_trans (blockMean_step hn hp _ (fun _ => 1) (fun _ => zero_le_one) ?_)
      (ih (by omega))
    intro ω hc
    simpa using (Nat.cast_le (α:=ℝ)).mpr
      (card_le_card (available_mono d ω (start_le b t)))

lemma blockMean_mono {f g : Drawing n L → ℝ} (d b t : ℕ)
    (h : ∀ ω, withinCap d ω t → f ω ≤ g ω) : blockMean d b t f ≤ blockMean d b t g := by
  apply mean_mono
  intro ω
  by_cases he : withinCap d ω t
  · exact mul_le_mul_of_nonneg_left (h ω he) (blockMass_nonneg _ _ _ _)
  simp [blockMass,he]

end LateClique
