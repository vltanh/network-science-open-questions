module

public import CubicPrecision.Draw

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CubicPrecision

variable {F n : ℕ} {l : List Draw}

private theorem lowerProd {p q : Draw → ℚ} {δ : ℚ} (hδ : δ ≤ 1)
    (h : ∀ d ∈ l, 0 ≤ p d ∧ (1-δ)*p d ≤ q d) :
    0 ≤ mass p l ∧ 0 ≤ mass q l ∧ (1-l.length*δ)*mass p l ≤ mass q l := by
  induction l with
  | nil => norm_num [mass]
  | cons a l ih =>
    obtain ⟨hp,ha⟩ := h a (List.mem_cons_self ..)
    have hp' := mul_nonneg (sub_nonneg.mpr hδ) hp
    obtain ⟨hP,hQ,hU⟩ := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have cross := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℚ) l.length)
      (sq_nonneg δ)) (mul_nonneg hp hP)
    change 0 ≤ p a * mass p l ∧ 0 ≤ q a * mass q l ∧
      (1-(↑(l.length+1):ℚ)*δ)*(p a * mass p l) ≤ q a * mass q l
    refine ⟨mul_nonneg hp hP, mul_nonneg (hp'.trans ha) hQ, ?_⟩
    push_cast
    linarith only [cross, mul_le_mul_of_nonneg_left hU hp', mul_le_mul_of_nonneg_right ha hQ]

theorem positive_prob (d : Draw) : 0 ≤ d.prob := div_nonneg d.item.nonneg d.total.nonneg

theorem positive_path (l : List Draw) : 0 ≤ mass Draw.prob l := by
  induction l with
  | nil => simp [mass]
  | cons a l ih => exact mul_nonneg (positive_prob a) ih

private theorem path (hn : 4 ≤ n) (hF : 1024*(n:ℚ)^4 ≤ 2^F) (h : traceOK n l) :
    let e := 960*(n:ℚ)^4 / 2^F
    (1-e)*mass Draw.prob l ≤ mass (Draw.sample F) l ∧
      mass (Draw.sample F) l ≤ (1+e)*mass Draw.prob l := by
  let δ := 160*(n:ℚ)^3 / 2^F
  let e := 960*(n:ℚ)^4 / 2^F
  have hq : (0:ℚ) < 2^F := by positivity
  have hδ : δ ≤ 1 := (powers (by exact_mod_cast hn) hF).1
  have hd : 0 ≤ δ := by unfold δ; positivity
  have he : e ≤ 1 := by
    rw [show e = 960*(n:ℚ)^4 / 2^F from rfl, div_le_iff₀ hq]
    linarith only [hF, show 0 ≤ (n:ℚ)^4 by positivity]
  have he0 : 0 ≤ e := by unfold e; positivity
  have bound : (l.length:ℚ)*δ ≤ e/2 := by
    have hL : (l.length:ℚ) ≤ 3*n := by exact_mod_cast h.1
    apply (mul_le_mul_of_nonneg_right hL hd).trans
    unfold δ e
    exact le_of_eq (by ring)
  have lo := lowerProd (p:=Draw.prob) (q:=Draw.sample F) (l:=l) hδ
    (fun d hd => ⟨positive_prob d,(localError hn hF (h.2 d hd)).1⟩)
  have hi := lowerProd (p:=Draw.sample F) (q:=Draw.prob) (l:=l) hδ (by
    intro d hmem
    have hp := positive_prob d
    obtain ⟨h1,h2⟩ := localError hn hF (h.2 d hmem)
    refine ⟨(mul_nonneg (sub_nonneg.mpr hδ) hp).trans h1, ?_⟩
    apply (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hδ)).trans
    change (1-δ)*((1+δ)*d.prob) ≤ d.prob
    linarith only [mul_nonneg (sq_nonneg δ) hp])
  have low := mul_le_mul_of_nonneg_right (show 1-e ≤ 1-l.length*δ by linarith) lo.1
  refine ⟨low.trans lo.2.2, ?_⟩
  have hh := mul_le_mul_of_nonneg_right (show 1-e/2 ≤ 1-l.length*δ by linarith) hi.1
  have hm := mul_le_mul_of_nonneg_left (hh.trans hi.2.2) (show 0 ≤ 1+e by linarith)
  have hu := mul_nonneg (mul_nonneg he0 (sub_nonneg.mpr he)) hi.1
  change mass (Draw.sample F) l ≤ (1+e)*mass Draw.prob l
  linarith only [hm,hu]

/-- A relative error bound for every finite set of admissible histories, `thm:event`. -/
theorem eventError {F n : ℕ} (hn : 4 ≤ n) (hF : 1024*(n:ℚ)^4 ≤ 2^F)
    {α : Type} (s : Finset α) (paths : α → List Draw) (h : ∀ t ∈ s, traceOK n (paths t)) :
    let e := 960*(n:ℚ)^4 / 2^F
    let p := ∑ t ∈ s, mass Draw.prob (paths t)
    let q := ∑ t ∈ s, mass (Draw.sample F) (paths t)
    (1-e)*p ≤ q ∧ q ≤ (1+e)*p := by
  dsimp only
  rw [mul_sum, mul_sum]
  exact ⟨sum_le_sum fun t ht => (path hn hF (h t ht)).1,
    sum_le_sum fun t ht => (path hn hF (h t ht)).2⟩

private theorem budget {ε : ℚ} (he : 0 < ε) (hF : precision n ε ≤ F) :
    1024*(n:ℚ)^4 ≤ 2^F ∧ 960*(n:ℚ)^4 / 2^F ≤ ε := by
  let t := min 1 ε
  let b := (Int.clog 2 (1/t)).toNat
  have ht : 0 < t := lt_min (by norm_num) he
  have h1 : (1:ℚ)/t ≤ 2^b := by
    rw [← zpow_natCast]
    have h := Int.self_le_zpow_clog (b:=2) (by decide) ((1:ℚ)/t)
    push_cast at h
    exact h.trans (zpow_le_zpow_right₀ (by norm_num) (Int.self_le_toNat _))
  have h2 : (n:ℚ) ≤ 2^Nat.clog 2 n := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have hw : (1024:ℚ)*n^4 ≤ 2^F*t := by
    calc
      _ ≤ (1024:ℚ)*(2^Nat.clog 2 n)^4 * (2^b*t) := by
        apply le_trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg n) h2 4) (show (0:ℚ) ≤ 1024 by norm_num))
        exact le_mul_of_one_le_right (by positivity) ((div_le_iff₀ ht).mp h1)
      _ = 2^(precision n ε)*t := by
        change _ = (2:ℚ)^(10+b+4*Nat.clog 2 n)*t
        rw [pow_add, pow_add, Nat.mul_comm, pow_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hF) ht.le
  have hq : (0:ℚ) < 2^F := by positivity
  constructor
  · exact hw.trans (mul_le_of_le_one_right hq.le (min_le_left _ _))
  · rw [div_le_iff₀ hq, mul_comm ε]
    apply le_trans _ (mul_le_mul_of_nonneg_left (min_le_right 1 ε) hq.le)
    linarith only [hw, show 0 ≤ (n:ℚ)^4 by positivity]

/-- Explicit sufficient precision for a rational tolerance, `thm:bits`. -/
theorem sufficient {F n : ℕ} {ε : ℚ} (hn : 4 ≤ n) (he : 0 < ε)
    (hF : precision n ε ≤ F) {α : Type} (s : Finset α) (paths : α → List Draw)
    (h : ∀ t ∈ s, traceOK n (paths t)) :
    let p := ∑ t ∈ s, mass Draw.prob (paths t)
    let q := ∑ t ∈ s, mass (Draw.sample F) (paths t)
    (1-ε)*p ≤ q ∧ q ≤ (1+ε)*p := by
  obtain ⟨hQ,he'⟩ := budget he hF
  have hp := sum_nonneg (s:=s) (f:=fun i => mass Draw.prob (paths i))
    fun _ _ => positive_path _
  have hE := eventError hn hQ s paths h
  exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left he' 1) hp).trans hE.1,
    hE.2.trans (mul_le_mul_of_nonneg_right (by linarith) hp)⟩

end CubicPrecision
