module

public import CycleTrace.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CycleTrace

private theorem powerGap (a b : ℕ) (h : a < b) : 1 ≤ (2:ℝ)^b - 2^a := by
  rw [le_sub_iff_add_le, add_comm]
  exact_mod_cast Nat.succ_le_iff.mpr (Nat.pow_lt_pow_right (by decide : 1 < 2) h)

/-- Positive integer samples isolate each monomial. See `lem:isolate`. -/
theorem isolate (r : ℕ) (I : Finset ℕ) (i : ℕ) (X : ℕ → ℝ) (B : ℝ)
    (hi : i ∈ I) (hr : ∀ j ∈ I, j ≤ r) (hB : 0 ≤ B)
    (hx : ∀ a : ℕ, 0 < a → a ≤ 2^I.card →
      |∑ j ∈ I, X j * (a : ℝ)^(r-j)| ≤ B) :
    |X i| ≤ (1+2^r : ℝ)^I.card * B := by
  induction I using Finset.strongInductionOn generalizing X B with
  | _ s ih =>
    by_cases hex : ∃ j ∈ s, j ≠ i
    · obtain ⟨j, hj, hji⟩ := hex
      let Y (k : ℕ) := ((2 : ℝ)^(r-k) - 2^(r-j)) * X k
      have he : ∀ a : ℕ, 0 < a → a ≤ 2^(s.erase j).card →
          |∑ k ∈ s.erase j, Y k * (a : ℝ)^(r-k)| ≤ (1+2^r : ℝ) * B := by
        intro a ha hab
        have h2 : 2*a ≤ 2^s.card := by
          rw [← card_erase_add_one hj, pow_succ', Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
          exact hab
        have hh := sum_erase_add s (fun k => Y k * (a : ℝ)^(r-k)) hj
        change ∑ k ∈ s.erase j, Y k * (a : ℝ)^(r-k) + _ = _ at hh
        rw [show Y j = 0 by simp [Y], zero_mul, add_zero] at hh
        rw [hh]
        let Z (b : ℕ) := ∑ k ∈ s, X k * (b : ℝ)^(r-k)
        calc
          _ = |Z (2*a) - 2^(r-j) * Z a| := by
            congr 1
            unfold Z
            rw [mul_sum, ← sum_sub_distrib]
            refine sum_congr rfl fun k _ => ?_
            rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow]
            unfold Y
            ring
          _ ≤ |Z (2*a)| + |2^(r-j) * Z a| := abs_sub _ _
          _ ≤ B + 2^r * B := by
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^(r-j))]
            exact add_le_add (hx _ (by omega) h2)
              (mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.sub_le r j))
                (hx a ha (by omega)) (abs_nonneg _) (by positivity))
          _ = _ := by ring
      have ht := ih (s.erase j) (erase_ssubset hj) Y ((1+2^r:ℝ)*B)
        (mem_erase.mpr ⟨Ne.symm hji, hi⟩)
        (fun k hk => hr k (mem_of_mem_erase hk)) (by positivity) he
      have hri := hr i hi
      have hrj := hr j hj
      have hgap : 1 ≤ |(2 : ℝ)^(r-i) - 2^(r-j)| := by
        rcases lt_or_gt_of_ne hji with hji | hij
        · rw [abs_sub_comm]
          exact (powerGap _ _ (show r-i < r-j by omega)).trans (le_abs_self _)
        · exact (powerGap _ _ (show r-j < r-i by omega)).trans (le_abs_self _)
      calc
        _ ≤ |Y i| := by
          unfold Y
          rw [abs_mul]
          exact le_mul_of_one_le_left (abs_nonneg _) hgap
        _ ≤ _ := ht.trans (by rw [← card_erase_add_one hj, pow_succ, mul_assoc])
    · have hs : s = {i} := by
        ext x
        rw [mem_singleton]
        exact ⟨fun hx => Classical.byContradiction fun hn => hex ⟨x,hx,hn⟩, fun hx => hx.symm ▸ hi⟩
      have hh : |X i| ≤ B := by
        simpa [hs] using hx 1 (by decide) (Nat.one_le_pow _ _ (by decide))
      exact hh.trans (le_mul_of_one_le_left hB (one_le_pow₀ (by simp)))

/-- A balancing integer exists at every length. See `lem:integer`. -/
theorem integerSample (r q k : ℕ) (s : ℝ) (hr : 0 < r) (hq : 0 < q)
    (hs : 0 < s) (he : s^2 = (q : ℝ)) :
    ∃ m : ℕ, 0 < m ∧ (q : ℝ)^k ≤ (m : ℝ)^(2*r) ∧
      (m : ℝ)^r * s^k ≤ 2^r * (q : ℝ)^k := by
  have hs1 : 1 ≤ s := by
    have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
    nlinarith
  have hex : ∃ t : ℕ, s^k ≤ (t:ℝ)^r := by
    refine ⟨q^k, ?_⟩
    have hk : s^k ≤ (q:ℝ)^k := pow_le_pow_left₀ hs.le (by nlinarith) _
    rw [Nat.cast_pow]
    exact hk.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ ((one_le_pow₀ hs1).trans hk) hr)
  let m := Nat.find hex
  have hm : s^k ≤ (m:ℝ)^r := Nat.find_spec hex
  have hp : 0 < m := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_pow hr.ne'] at hm
    exact (pow_pos hs k).not_ge hm
  have hl : ((m-1:ℕ):ℝ)^r ≤ s^k :=
    (not_le.mp (Nat.find_min hex (show m-1 < m by omega))).le
  refine ⟨m,hp,?_,?_⟩
  · rw [← he, ← pow_mul, Nat.mul_comm, Nat.mul_comm 2 r, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hm 2
  · have hup : (m:ℝ)^r ≤ 2^r * s^k := by
      by_cases hm1 : m = 1
      · simp only [hm1, Nat.cast_one, one_pow]
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hs1)
      · have hhalf : (m:ℝ) ≤ 2*((m-1:ℕ):ℝ) := by
          exact_mod_cast (show m ≤ 2*(m-1) by omega)
        calc
          _ ≤ (2*((m-1:ℕ):ℝ))^r := pow_le_pow_left₀ (by positivity) hhalf r
          _ ≤ _ := by rw [mul_pow]; gcongr
    calc
      _ ≤ 2^r * s^k * s^k := mul_le_mul_of_nonneg_right hup (by positivity)
      _ = _ := by rw [mul_assoc, ← mul_pow, ← sq, he]

/-- The aggregate error forces each coefficient to obey its individual bound. See `lem:sampling`. -/
theorem sampling (r q : ℕ) (s C : ℝ) (h : ℕ) (T A : ℕ → ℕ → ℝ)
    (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) (he : s^2 = (q : ℝ)) (hc : 0 ≤ C)
    (hT : Expansion r q T A C h) (hF : Fits r q s T) :
    ∃ (B : ℝ) (H : ℕ), 0 ≤ B ∧ ∀ i < r, ∀ k : ℕ, 0 < k →
      |A i k|^(2*r) ≤ B * (k : ℝ)^H * ((q : ℝ)^(r+i))^k := by
  obtain ⟨D,l,hD,hF⟩ := hF
  let Z : ℝ := C + D * (1+ (2^r)^r * 2^r)
  let Y : ℝ := (1+2^r)^r * Z
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hy : 0 ≤ Y := by unfold Y; positivity
  refine ⟨Y^(2*r), (h+l)*(2*r), by positivity, ?_⟩
  intro i hi k hk
  obtain ⟨m,hm,hlo,hup⟩ := integerSample r q k s hr hq hs he
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  let X (j : ℕ) := A j k * (m:ℝ)^(r-j)
  have hX : ∀ a : ℕ, 0 < a → a ≤ 2^(range r).card →
      |∑ j ∈ range r, X j * (a:ℝ)^(r-j)| ≤ Z * (k:ℝ)^(h+l) * (q:ℝ)^k := by
    intro a ha hab
    rw [card_range] at hab
    have hab' : (a:ℝ) ≤ 2^r := by exact_mod_cast hab
    have hm' : 0 < a*m := Nat.mul_pos ha hm
    have hmq : (q:ℝ)^k + ((a*m:ℕ):ℝ)^r * s^k ≤ (1+ (2^r)^r * 2^r) * (q:ℝ)^k :=
      calc
        _ = (q:ℝ)^k + (a:ℝ)^r * ((m:ℝ)^r * s^k) := by
          rw [Nat.cast_mul, mul_pow, mul_assoc]
        _ ≤ (q:ℝ)^k + ((2:ℝ)^r)^r * (2^r * (q:ℝ)^k) := by gcongr
        _ = _ := by ring
    let U := ∑ j ∈ range r, A j k * ((a*m:ℕ):ℝ)^(r-j)
    have hU : ∑ j ∈ range r, X j * (a:ℝ)^(r-j) = U := by
      refine sum_congr rfl fun j _ => ?_
      unfold X
      rw [Nat.cast_mul, mul_pow]
      ring
    rw [hU]
    calc
      _ ≤ |T (a*m) k - U| + |T (a*m) k| := by
        simpa [abs_sub_comm] using abs_sub_le U (T (a*m) k) 0
      _ ≤ C * (k:ℝ)^h * (q:ℝ)^k + D * (k:ℝ)^l * ((q:ℝ)^k + ((a*m:ℕ):ℝ)^r * s^k) :=
        add_le_add (hT _ k hm' hk) (hF _ k hm' hk)
      _ ≤ C * (k:ℝ)^(h+l) * (q:ℝ)^k +
          D * (k:ℝ)^(h+l) * ((1+ (2^r)^r * 2^r) * (q:ℝ)^k) := by
        gcongr <;> omega
      _ = _ := by unfold Z; ring
  have hiso : |X i| ≤ Y * (k:ℝ)^(h+l) * (q:ℝ)^k := by
    have hs' := isolate r (range r) i X _ (mem_range.mpr hi)
      (fun j hj => (mem_range.mp hj).le) (by positivity) hX
    rw [card_range] at hs'
    exact hs'.trans (le_of_eq (by unfold Y; ring))
  apply le_of_mul_le_mul_right _ (show 0 < ((q:ℝ)^k)^(r-i) by positivity)
  calc
    _ ≤ |A i k|^(2*r) * ((m:ℝ)^(2*r))^(r-i) := by gcongr
    _ = |X i|^(2*r) := by
      unfold X
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)^(r-i)), mul_pow,
        ← pow_mul, ← pow_mul, Nat.mul_comm (2*r) (r-i)]
    _ ≤ (Y * (k:ℝ)^(h+l) * (q:ℝ)^k)^(2*r) := pow_le_pow_left₀ (abs_nonneg _) hiso _
    _ = _ := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_assoc
        (Y^(2*r) * (k:ℝ)^((h+l)*(2*r))), ← pow_add]
      have heq : k*(2*r) = (r+i)*k + k*(r-i) := by
        rw [Nat.mul_comm (r+i), ← Nat.mul_add]
        congr 1
        omega
      rw [heq]

end CycleTrace
