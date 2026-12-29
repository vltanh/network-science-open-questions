module

public import SparseColours.SplitRate

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {a b n k : ℕ} {C : ℝ} {X : ℕ → ℝ}
open Real (sqrt)

lemma charge_anti (h : 0 < C) (ha : 0 < a) (hh : a ≤ n) :
    charge C n ≤ charge C a := by
  apply div_le_div_of_nonneg_left h.le (by positivity)
  exact Real.sqrt_le_sqrt (by exact_mod_cast hh)

lemma pay_split (h : 0 < C) (ha : 0 < a) (hh : 6*a ≤ 5*n) :
    charge (20*C) n + charge C n ≤ charge (20*C) a := by
  have hn : 0 < n := by omega
  have hs : 21*sqrt a ≤ 20*sqrt n := by
    have hc : 6*(a:ℝ) ≤ 5*(n:ℝ) := by exact_mod_cast hh
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    linarith
  unfold charge
  field_simp
  linarith

lemma tiled_sizes {p m j j' : ℕ} (hk : 12 ≤ k) (hm : m ≤ 3*p) (hj : j ≤ m) :
    m*k+j ≤ 6*(p*k+j') := by
  have hh := Nat.mul_le_mul_right k hm
  have h₀ : m ≤ m*k := Nat.le_mul_of_pos_right _ (by omega)
  rw [mul_assoc] at hh
  omega

lemma tiled (h : SizeControl C X) (hk : 12 ≤ k) (m : ℕ) (hm : 1 ≤ m)
    (j : ℕ) (hj : j ≤ m) :
    X k - charge (21*C) k + charge (20*C) (m*k+j) ≤ X (m*k+j) := by
  induction m using Nat.strong_induction_on generalizing j with
  | ind m ih =>
    by_cases he : m = 1
    · subst m
      have h₀ : charge (21*C) k = charge (20*C) k + charge C k := by unfold charge; ring
      have h₁ := h.pos
      rw [one_mul]
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
      · rw [add_zero,h₀]
        linarith [show 0 < charge C k by unfold charge; positivity]
      · have h₂ := charge_anti h₁ (by omega : 0 < k) (Nat.le_succ k)
        have h₃ := charge_anti (show 0 < 20*C by positivity) (by omega : 0 < k) (Nat.le_succ k)
        linarith only [h₀,h₂,h₃,h.adjacent k (k+1) rfl (by omega)]
    let p := m/2
    let r := m-p
    let l := min j p
    let a := p*k+l
    let b := r*k+(j-l)
    let n := m*k+j
    have h₀ : p+r=m := by unfold r p; omega
    have hp : 1 ≤ p ∧ p < m ∧ m ≤ 3*p := by unfold p; omega
    have hr : 1 ≤ r ∧ r < m ∧ m ≤ 3*r := by unfold r p; omega
    have hl : l ≤ p ∧ l ≤ j ∧ j-l ≤ r := by unfold l; omega
    have hn : 12 ≤ n := by
      have he : k ≤ m*k := Nat.le_mul_of_pos_left _ hm
      unfold n
      omega
    have ha : n ≤ 6*a := tiled_sizes hk hp.2.2 hj
    have hb : n ≤ 6*b := tiled_sizes hk hr.2.2 hj
    have hh : a+b=n := by
      unfold a b n
      rw [add_add_add_comm,← add_mul,h₀,Nat.add_sub_of_le hl.2.1]
    let d := X k - charge (21*C) k + charge (20*C) n
    apply le_trans (show d ≤ (d + charge C n) - charge C n by linarith)
    apply h.balanced a b n hh hn ha hb
    · have hs := pay_split h.pos (by omega : 0 < a) (by omega : 6*a ≤ 5*n)
      exact le_trans (by dsimp only [d]; rw [add_assoc]; exact add_le_add le_rfl hs)
        (ih p hp.2.1 hp.1 l hl.1)
    · have hs := pay_split h.pos (by omega : 0 < b) (by omega : 6*b ≤ 5*n)
      exact le_trans (by dsimp only [d]; rw [add_assoc]; exact add_le_add le_rfl hs)
        (ih r hr.2.1 hr.1 (j-l) hl.2.2)

lemma tiled_lower (h : SizeControl C X) (hk : 12 ≤ k) (hn : k^2 ≤ n) :
    X k - charge (21*C) k ≤ X n := by
  have hp : 0 < k := by omega
  have hh := (Nat.le_div_iff_mul_le hp).mpr (show k*k ≤ n by simpa [sq] using hn)
  have hx := tiled h hk (n/k) (by omega) (n%k) ((Nat.mod_lt n hp).le.trans hh)
  rw [Nat.div_add_mod' n k] at hx
  have h₀ := h.pos
  exact (le_add_of_nonneg_right (show 0 ≤ charge (20*C) n by unfold charge; positivity)).trans hx

end SparseColours.Occ
