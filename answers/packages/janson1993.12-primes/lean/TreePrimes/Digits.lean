module

public import TreePrimes.Quotients

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TreePrimes


def cap (r q : ℕ) := if q+2 ≤ 3*r then 3 else 1

private def allowed (r q b d : ℕ) :=
  b ≤ 1 ∧ 0 < d ∧ d+b = cap r q ∧ 3*r ≤ d*q+1

def tight (n m j q : ℕ) :=
  2*(n%q + m%q + j%q) ≤ cap (n%q) q * q + 1

private lemma odd_cap (r q p : ℕ) (hp : p%2 = 1) :
    (cap r q * p)%2 = 1 := by
  rw [Nat.mul_mod, hp, cap]
  split <;> decide

private lemma finish (q r m j b d : ℕ) (hr : r < q) (hm : m < q) (hj : j < q)
    (ha : allowed r q b d) (he : m+2*j = r+b*q) (hl : m+3*r ≤ d*q+1) :
    tight r m j q := by
  rw [tight, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hj,
    ← ha.2.2.1, add_mul]
  omega

private lemma low (p x t w l : ℕ) (ht : t < x)
    (hw : w < 2*p) (hl : 1 ≤ l) (hc : 3*t ≤ l*x+1) (ho : (w+l)%2 = 1) :
    ∃ c d a f : ℕ, allowed t x c d ∧ a < 2 ∧ f < p ∧ a+2*f+c=w ∧ d+a ≤ l := by
  by_cases h : x+2 ≤ 3*t
  · have hl₂ : 2 ≤ l := by
      by_contra! he
      rw [show l = 1 by omega, one_mul] at hc
      omega
    by_cases hh : l = 2
    · subst l
      refine ⟨1, 2, 0, w/2, ?_, by omega, by omega, by omega, by omega⟩
      simp [allowed, cap, h, hc]
    · refine ⟨0, 3, w%2, w/2, ?_, by omega, by omega, by omega, by omega⟩
      simp [allowed, cap, h]
      omega
  · refine ⟨0, 1, w%2, w/2, ?_, by omega, by omega, by omega, by omega⟩
    simp [allowed, cap, h]
    omega

private lemma split_digits (p h : ℕ) (hp₃ : ¬ 3 ∣ p) (hp : 5 ≤ p) (ho : p%2 = 1)
    (r b d : ℕ) (hr : r < p^(h+1)) (ha : allowed r (p^(h+1)) b d) :
    ∃ m j : ℕ, m < p^(h+1) ∧ j < p^(h+1) ∧
      m+2*j = r+b*p^(h+1) ∧ m+3*r ≤ d*p^(h+1)+1 ∧
      ∀ i, 0 < i → i ≤ h+1 → tight r m j (p^i) := by
  induction h generalizing r b d with
  | zero =>
    rw [pow_one] at hr ha ⊢
    have h₁ := Nat.mul_le_mul_right p ha.1
    rw [one_mul] at h₁
    have h₂ := ha.2.2.2
    have h₃ := odd_cap r p p ho
    rw [← ha.2.2.1, add_mul] at h₃
    let w := r+b*p
    have hw : w = r+b*p := rfl
    refine ⟨w%2, w/2, by omega, by omega, by omega, by omega, ?_⟩
    intro i hi hi'
    rw [show i = 1 by omega, pow_one]
    exact finish p r _ _ b d hr (by omega) (by omega) ha (by omega) (by omega)
  | succ h ih =>
    let x := p^(h+1)
    have hx : 5 ≤ x := hp.trans (Nat.le_self_pow (by omega) p)
    have hq : p^(h+1+1) = p*x := pow_succ' p (h+1)
    rw [hq] at hr ha ⊢
    let e := r/x
    let t := r%x
    have ht : t < x := Nat.mod_lt _ (by omega)
    have hr' : r = t+e*x := (Nat.mod_add_div' r x).symm
    have he : e < p := (Nat.div_lt_iff_lt_mul (by omega)).mpr hr
    have hb := Nat.mul_le_mul_right p ha.1
    rw [one_mul] at hb
    have hh := ha.2.2.2
    have hh' : 3*e < d*p := by
      by_contra! hh'
      have hlt : 3*e ≠ d*p := by
        intro hd
        have h₁ : d ≤ 3 := by
          have hv := ha.2.2.1
          unfold cap at hv
          split at hv <;> omega
        have h₀ := ha.2.1
        have h₂ : 3 ∣ d*p := hd ▸ dvd_mul_right 3 e
        rcases Nat.prime_three.dvd_mul.mp h₂ with hd' | hp'
        · have h₃ : d=3 := by omega
          rw [h₃] at hd
          omega
        · exact False.elim (hp₃ hp')
      have ht' := Nat.mul_le_mul_right x (show d*p+1 ≤ 3*e by omega)
      nlinarith
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (le_of_lt hh')
    have hcl : 3*t ≤ l*x+1 := by
      rw [← mul_assoc,hl,add_mul] at hh
      nlinarith
    have hw := odd_cap r (p*x) p ho
    rw [← ha.2.2.1, add_mul, hl] at hw
    obtain ⟨c,g,a,f,hg,ha',hf,hw',hd'⟩ :=
      low p x t (e+b*p) l ht (by omega) (by omega) hcl (by omega)
    obtain ⟨m,j,hm,hj,heq,hlim,hall⟩ := ih t c g ht hg
    change m < x at hm
    change j < x at hj
    change m+2*j = t+c*x at heq
    change m+3*t ≤ g*x+1 at hlim
    have hm' : m+a*x < p*x := by nlinarith
    have hj' : j+f*x < p*x := by nlinarith
    have heq' : (m+a*x)+2*(j+f*x) = r+b*(p*x) := by
      nlinarith [congrArg (fun n : ℕ => n*x) hw']
    have hlim' : m+a*x+3*r ≤ d*(p*x)+1 := by
      rw [← mul_assoc,hl,add_mul]
      nlinarith [Nat.mul_le_mul_right x hd']
    refine ⟨_,_,hm',hj',heq',hlim',?_⟩
    intro i hi hi'
    rcases lt_or_eq_of_le hi' with hlo | rfl
    · have hv : p^i ∣ x := Nat.pow_dvd_pow p (by omega)
      have hmod (n z : ℕ) : (n+z*x)%(p^i) = n%(p^i) := by
        rw [← Nat.mod_mod_of_dvd _ hv, Nat.add_mul_mod_self_right, Nat.mod_mod_of_dvd _ hv]
      rw [tight, hmod, hmod, hr', hmod]
      exact hall i hi (by omega)
    · rw [hq]
      exact finish _ _ _ _ _ _ hr hm' hj' ha heq' hlim'

lemma digits (n p : ℕ) (hp : p.Prime) (h : 5 ≤ p) :
    ∃ j ≤ n/2, ∀ i ∈ Ico 1 (Nat.log p (4*n)+1), tight n (n-2*j) j (p^i) := by
  let k := Nat.log p (4*n)
  have hq : 4*n < p^(k+1) := Nat.lt_pow_succ_log_self hp.one_lt _
  have ha : allowed n (p^(k+1)) 0 1 := by
    simp [allowed,cap,show ¬ p^(k+1)+2 ≤ 3*n by omega]
    omega
  have hp₃ : ¬ 3 ∣ p := by
    intro hh
    have := (hp.dvd_iff_eq (show 3 ≠ 1 by decide)).mp hh
    omega
  obtain ⟨m,j,_,_,hm,_,ht⟩ :=
    split_digits p k hp₃ h (hp.eq_two_or_odd.resolve_left (by omega)) n 0 1 (by omega) ha
  rw [zero_mul,add_zero] at hm
  refine ⟨j, by omega, ?_⟩
  intro i hi
  have h₁ : 1 ≤ i ∧ i < k+1 := mem_Ico.mp hi
  rw [show n-2*j = m by omega]
  exact ht i h₁.1 (by omega)

lemma tight_eval (n j q : ℕ) (hn : 0 < n) (hj : j ≤ n/2) (hq : 5 ≤ q)
    (he : tight n (n-2*j) j q) :
    level n q + (2*n-j-1)/q + (n-2*j)/q + j/q = (2*(2*n-j-1))/q := by
  apply le_antisymm (quotient n j q hn hj hq)
  let a := 2*n-j-1
  let m := n-2*j
  have ha : a+1 = n+m+j := by unfold a m; omega
  have hjq := Nat.div_add_mod j q
  have hmq := Nat.div_add_mod m q
  have hnq := Nat.div_add_mod n q
  have haq := Nat.div_add_mod a q
  have ham := Nat.mod_lt a (show 0 < q by omega)
  have hb : 2*(n%q+m%q+j%q) ≤ cap (n%q) q * q+1 := he
  have hc : 2*a < (2*(level n q+m/q+j/q)+1)*q := by
    rw [cap] at hb
    rw [level, add_mul, one_mul, mul_assoc, mul_comm _ q, mul_add q, mul_add q, mul_add q]
    split at hb <;> rename_i hh
    · rw [ite_eq_left hh,mul_one]
      omega
    · rw [ite_eq_right hh,mul_zero]
      omega
  have hd : 2*a < (level n q+a/q+m/q+j/q+1)*q := by
    by_cases hl : level n q+m/q+j/q ≤ a/q
    · exact lt_of_lt_of_le hc (Nat.mul_le_mul_right q (by omega))
    · have hu : 2*a < (2*(a/q)+2)*q := by
        rw [add_mul, mul_assoc, mul_comm (a/q)]
        omega
      exact lt_of_lt_of_le hu (Nat.mul_le_mul_right q (by omega))
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr hd)

end TreePrimes
