module

public import SparseColours.Identify

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

variable {u : V} {U : Finset V} {x : Graph V} {e : Pair V} {j : ℕ}

def tag (U : Finset V) (e : Pair V) := if e.val.1 ∈ U then e.val.1 else e.val.2

lemma decode (h : valid u U e) (a : Pair V) (ha : foldEdge u U e = a) :
    e.val = (if a.val.1 = u then tag U e else a.val.1,
             if a.val.2 = u then tag U e else a.val.2) := by
  subst a
  rw [folded h]
  simp only [valid,ne_eq,incident_iff,internal] at h
  simp only [point,tag]
  apply Prod.ext <;> dsimp only <;> split_ifs <;> grind

def preimages (u : V) (U : Finset V) (a : Pair V) :=
  (univ.filter (valid u U)).filter fun e => foldEdge u U e = a

lemma mem_preimages {a : Pair V} :
    e ∈ preimages u U a ↔ valid u U e ∧ foldEdge u U e = a := by simp [preimages]

lemma preimages_in (a : Pair V) (h : incident u a = true) :
    (preimages u U a).card ≤ U.card := by
  apply card_le_card_of_injOn (tag U)
  · intro e he
    obtain ⟨hv,ha⟩ := mem_preimages.mp he
    have hm := (folded_root hv).mp (ha.symm ▸ h)
    simp only [meets,decide_eq_true_eq] at hm
    simp only [Finset.mem_coe,tag]
    split <;> grind
  · intro e he f hf hef
    obtain ⟨hv,ha⟩ := mem_preimages.mp he
    obtain ⟨hw,hb⟩ := mem_preimages.mp hf
    exact Subtype.ext (by rw [decode hv a ha,decode hw a hb,hef])

lemma preimages_out (a : Pair V) (h : incident u a ≠ true) :
    (preimages u U a).card ≤ 1 := by
  have he (e : Pair V) (he : e ∈ preimages u U a) : e = a := by
    obtain ⟨hv,ha⟩ := mem_preimages.mp he
    exact (folded_out hv (mt (folded_root hv).mpr (ha.symm ▸ h))).symm.trans ha
  exact card_le_one.mpr fun e h₁ f h₂ => (he e h₁).trans (he f h₂).symm

def factor (u : V) (j : ℕ) (e : Pair V) : ℝ :=
  if incident u e = true then ((j:ℝ)+1) else 1

lemma factor_nn (u : V) (j : ℕ) (e : Pair V) : 0 ≤ factor u j e := by
  unfold factor
  split <;> positivity

lemma multiplicity (u : V) (hU : U.card ≤ j) (a : Pair V) :
    ((preimages u U a).card : ℝ) ≤ factor u j a := by
  unfold factor
  split
  · rename_i h
    exact le_trans (by exact_mod_cast (preimages_in a h).trans hU) (le_add_of_nonneg_right zero_le_one)
  · rename_i h
    exact_mod_cast preimages_out (U:=U) a h

lemma fold_average (u : V) (hU : U.card ≤ j) {f : Pair V → ℝ} (hf : ∀ a, 0 ≤ f a) :
    avg (fun e => if valid u U e then f (foldEdge u U e) else 0) ≤
      avg (fun a => factor u j a * f a) := by
  rw [avg,avg,← sum_filter,← sum_fiberwise _ (foldEdge u U)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro a _
  calc
    _ = ∑ _e ∈ preimages u U a, f a := sum_congr rfl fun _ he =>
      congrArg f (mem_preimages.mp he).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (multiplicity u hU a) (hf _)


def pull (u : V) (U : Finset V) (f : Graph V → ℝ) (x : Graph V) :=
  if clean u U x then f (foldGraph u U x) else 0

def tilt (u : V) (j : ℕ) (f : Graph V → ℝ) (x : Graph V) :=
  ((j:ℝ)+1)^(degree (incident u) x) * f x

lemma tilt_cons (u : V) (j : ℕ) (f : Graph V → ℝ) (x : Graph V) (a : Pair V) :
    tilt u j f (a ::ₘ x) =
      ((j:ℝ)+1)^(degree (incident u) x) * (factor u j a * f (a ::ₘ x)) := by
  by_cases he : incident u a = true
  · simp only [tilt,factor,he,ite_true,(incident_step _ he _).1,pow_succ,mul_assoc]
  · simp [tilt,factor,he,(absent_step _ he _).1]

lemma fold_words (u : V) (hU : U.card ≤ j) {f : Graph V → ℝ} (hf : ∀ y, 0 ≤ f y) (m : ℕ) :
    draws (pull u U f) m 0 ≤ draws (tilt u j f) m 0 := by
  induction m generalizing f with
  | zero => simp [draws,pull,tilt,degree,removed,foldGraph]
  | succ m ih =>
    let g (y : Graph V) := avg (fun a => factor u j a * f (a ::ₘ y))
    have hh (y : Graph V) : 0 ≤ g y :=
      avg_nonneg fun a => mul_nonneg (factor_nn _ _ _) (hf _)
    rw [draws_succ,draws_succ]
    refine le_trans ?_ ((ih hh).trans_eq ?_)
    · apply draws_le
      intro y
      by_cases h : clean u U y
      · simpa only [pull,clean_cons,h,and_true,ite_true,fold_cons,g] using
          fold_average u hU (fun a => hf (a ::ₘ foldGraph u U y))
      · simp [pull,h]
    · apply draws_congr
      intro y _
      simp only [tilt_cons,mul_avg]
      rfl

lemma fold_mass (L : ℕ) (u : V) (hU : U.card ≤ j) {f : Graph V → ℝ} (hf : ∀ y, 0 ≤ f y) :
    mass L (pull u U f) ≤ mass L (tilt u j f) :=
  sum_le_sum fun m _ => fold_words u hU hf m

lemma internal_count (U : Finset V) :
    ∑ a : Pair V, (if internal U a then (1:ℝ) else 0) ≤ (U.card:ℝ)^2 := by
  have hh : (univ.filter (internal U)).card ≤ (U ×ˢ U).card := by
    refine card_le_card_of_injOn Subtype.val ?_ (Subtype.val_injective.injOn)
    intro a ha
    exact mem_product.mpr (mem_filter.mp ha).2
  rw [sum_boole]
  rw [card_product] at hh
  rw [sq]
  exact_mod_cast hh

namespace Frame

variable (p : Frame V)

include p in
lemma internal_bound (hU : U.card ≤ j) :
    avg (fun a : Pair V => if internal U a then (1:ℝ) else 0) ≤
      (2 / (Fintype.card V:ℝ)) * (2 / Fintype.card V) * (j:ℝ)^2 := by
  rw [avg,pair_normalise]
  have hn := p.npos
  have hd := p.nsub
  refine (mul_le_mul_of_nonneg_left ((internal_count U).trans
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hU : (U.card:ℝ) ≤ j) 2))
    (by positivity : 0 ≤ ((Fintype.card V:ℝ) * (Fintype.card V-1))⁻¹)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  field_simp
  linarith only [p.n2]

lemma folded_hazard (r : ℕ) (u : V) (hU : U.card ≤ j) (x : Graph V) :
    avg (fun e => if valid u U e then
      flag (incident u) (foldEdge u U e) * charged p.q r x (foldEdge u U e) else 0) ≤
    ((j:ℝ)+1) * ((2 / Fintype.card V) * p.hazard r u x) := by
  refine (fold_average u hU (fun a => mul_nonneg (flag_nn (incident u) a)
    (charged_nonneg p.q r x a))).trans_eq ?_
  rw [← p.incident_hazard,← mul_avg]
  congr 1
  funext a
  by_cases h : incident u a = true <;> simp [flag,factor,h]

end Frame

end SparseColours.Occ
