module

public import LateClique.Visits

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {n L t b d i j W : ℕ} {ω : Drawing n L} {p : Slot L} {v : Fin n}

variable {χ ψ : Pattern L} {r : Block b L}
variable {ν : Slot L → Fin d} {S T : Finset (Fin n)}

variable {A : Finset (Finset (Fin n))}

def leftover (ω : Drawing n L) (ν : Slot L → Fin d)
    (f : Fin d → Finset (Fin n)) (u : missingVisits ω ν) :=
  decide (u.val.1 ∈ f u.val.2)

lemma decode {f g : Fin d → Finset (Fin n)}
    (h : combine ω ν f = combine ω ν g) (h' : leftover ω ν f = leftover ω ν g) :
    f = g := by
  funext j
  ext v
  by_cases hv : (v,j) ∈ missingVisits ω ν
  · simpa [leftover] using congrFun h' ⟨(v,j),hv⟩
  rw [missingVisits,mem_compl,not_not] at hv
  obtain ⟨p,_,he⟩ := mem_image.mp hv
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  simpa [combine] using congrFun h p

lemma combined_closed
    (h : ∀ T ∈ A, visitCount b ω ν T = visitCount b ω ν S)
    (f : Fin d → ↥A) :
    combine ω ν (fun j => (f j).val) ∈ patterns b (reads ω S) := by
  apply mem_patterns.mpr
  funext r
  rw [combined_profile,reads_profile _ _ ν]
  exact sum_congr rfl fun j _ => congrFun (h _ (f j).property) _

lemma encode_bound (hc : visitLabels ω ν)
    (h : ∀ T ∈ A, visitCount b ω ν T = visitCount b ω ν S) :
    #A^d ≤ #(patterns b (reads ω S)) * 2^(d*n-2*L) := by
  let encode (f : Fin d → ↥A) :
      (↥(patterns b (reads ω S))) × (↥(missingVisits ω ν) → Bool) :=
    (⟨combine ω ν (fun j => (f j).val),combined_closed h f⟩,
      leftover ω ν (fun j => (f j).val))
  have hinj : Function.Injective encode := by
    intro f g he
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    have he' := decode (congrArg Subtype.val he₁) he₂
    exact funext fun j => Subtype.ext (congrFun he' j)
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,
    Fintype.card_fin,Fintype.card_bool,missing_card hc] using
    Fintype.card_le_of_injective encode hinj

lemma risk_bound {N C X Q H : ℝ} (hN : 0 ≤ N) (hC : 0 < C)
    (hH : 0 ≤ H) (h₁ : N^3 ≤ C*X) (h₂ : C*Q^2 ≤ 1)
    (h₃ : X^2 ≤ H^6*C) :
    N * Q ≤ H := by
  apply le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) hH
  rw [mul_pow,show N^6 = (N^3)^2 by ring]
  apply le_of_mul_le_mul_left _ hC
  calc
    _ ≤ C * ((C*X)^2 * Q^6) := by gcongr
    _ = X^2 * (C*Q^2)^3 := by ring
    _ ≤ X^2 * 1^3 := by gcongr
    _ ≤ C * H^6 := by simpa [mul_comm] using h₃

lemma high_class {R H : ℝ} (hd : 3 ≤ d) (hc : visitLabels ω ν)
    (hH : 0 ≤ H) (hR : ((2:ℝ)^(d*n-2*L))^2 ≤ H^6 * R)
    (h : ∀ T ∈ A, visitCount b ω ν T = visitCount b ω ν S)
    (hr : R ≤ #(patterns b (reads ω S))) :
    (∑ T ∈ A, matchChance b (reads ω T)) ≤ H := by
  have he (T) (ht : T ∈ A) : matchChance b (reads ω T) = matchChance b (reads ω S) :=
    patterns_mean_same (mem_patterns.mpr (read_same (h T ht)))
      (fun ψ => if pairsOnly ψ then (1:ℝ) else 0)
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  have hp : (0:ℝ) < #(patterns b (reads ω S)) := by exact_mod_cast patterns_pos _ _
  refine risk_bound (X:=(2:ℝ)^(d*n-2*L)) (by positivity) hp hH ?_
    (chance_squared _ _) (hR.trans (mul_le_mul_of_nonneg_left hr (by positivity)))
  by_cases ha : #A = 0
  · rw [ha,Nat.cast_zero,zero_pow (by norm_num : 3 ≠ 0)]
    positivity
  have h' := (Nat.pow_le_pow_right (Nat.pos_of_ne_zero ha) hd).trans (encode_bound hc h)
  exact_mod_cast h'

lemma sum_classes {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    (A : Finset X) (index : X → I) (f : X → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (h : ∀ x ∈ A, ∀ B : Finset X, (∀ y ∈ B, index y = index x) → ∑ y ∈ B, f y ≤ H) :
    ∑ y ∈ A, f y ≤ Fintype.card I * H := by
  rw [← sum_fiberwise A index f,← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  by_cases hh : (A.filter (fun y => index y = i)).Nonempty
  · obtain ⟨x,hx⟩ := hh
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact h x hx _ fun y hy => (mem_filter.mp hy).2.trans he.symm
  simpa [not_nonempty_iff_eq_empty.mp hh] using hH

def highCuts (b : ℕ) (R : ℝ) (ω : Drawing n L) : Finset (Finset (Fin n)) :=
  univ.filter fun S => R ≤ #(patterns b (reads ω S))

lemma sum_high {R H : ℝ} (hd : 3 ≤ d) (hb : 0 < b) (hc : withinCap d ω (2*L))
    (hH : 0 ≤ H) (hR : ((2:ℝ)^(d*n-2*L))^2 ≤ H^6 * R) :
    ∑ S ∈ highCuts b R ω, matchChance b (reads ω S) ≤
      ((2*b+1:ℕ):ℝ)^((L/b+1)*d) * H := by
  obtain ⟨ν,hν⟩ := visits_exist hc
  let index (S : Finset (Fin n)) (u : Block b L × Fin d) : Fin (2*b+1) :=
    ⟨visitCount b ω ν S u,Nat.lt_succ_of_le (visit_bound hb ω ν S u)⟩
  have he :  Fintype.card ((Block b L × Fin d) → Fin (2*b+1)) =
      (2*b+1)^((L/b+1)*d) := by simp [Block]
  rw [← Nat.cast_pow,← he]
  apply sum_classes _ index _ hH
  intro S hs B hh
  exact high_class hd hν hH hR (fun T ht =>
    funext fun u => congrArg Fin.val (congrFun (hh T ht) u)) (mem_filter.mp hs).2

def highEvent (b : ℕ) (R : ℝ) (ω : Drawing n L) :=
  ∃ S ∈ highCuts b R ω, pairsOnly (reads ω S)

lemma shuffled_cuts (e : Shuffle b L) (ω : Drawing n L) (R : ℝ) :
    highCuts b R (ω ∘ e.val) = highCuts b R ω := by
  ext S
  have hh : reads (ω ∘ e.val) S = (reads ω S) ∘ e.val := rfl
  simp only [highCuts,mem_filter,hh,patterns_eq (shuffle_profile e (reads ω S))]

lemma high_event_bound {R H : ℝ} (hd : 3 ≤ d) (hb : 0 < b) (hn : 0 < n)
    (hH : 0 ≤ H) (hR : ((2:ℝ)^(d*n-2*L))^2 ≤ H^6 * R) :
    blockMean d b (2*L) (fun ω : Drawing n L => if highEvent b R ω then 1 else 0) ≤
      ((2*b+1:ℕ):ℝ)^((L/b+1)*d) * H := by
  let C := ((2*b+1:ℕ):ℝ)^((L/b+1)*d) * H
  have hc : 0 ≤ C := by unfold C; positivity
  rw [blockMean_shuffle hb]
  refine le_trans (blockMean_mono d b (2*L) (g:=fun _ : Drawing n L => C) ?_) ?_
  · intro ω hw
    let f (S : Finset (Fin n)) (e : Shuffle b L) : ℝ :=
      if pairsOnly (reads ω S ∘ e.val) then 1 else 0
    have h₁ (e : Shuffle b L) :
        (if highEvent b R (ω ∘ e.val) then (1:ℝ) else 0) ≤ ∑ S ∈ highCuts b R ω, f S e := by
      have hf (S) (_ : S ∈ highCuts b R ω) : 0 ≤ f S e := by unfold f; split <;> norm_num
      split
      · rename_i hex
        obtain ⟨S,hs,hp⟩ := hex
        rw [shuffled_cuts] at hs
        refine le_trans ?_ (single_le_sum hf hs)
        exact le_of_eq (ite_eq_left hp).symm
      exact sum_nonneg hf
    refine (mean_mono h₁).trans ?_
    rw [mean_sum _ f]
    exact sum_high hd hb hw hH hR
  have hu := mul_le_mul_of_nonneg_left (blockMean_one d b hn (L:=L) le_rfl) hc
  simp only [blockMean,mul_one] at hu
  rw [← mean_scale] at hu
  simpa only [blockMean,mul_comm C] using hu

end LateClique
