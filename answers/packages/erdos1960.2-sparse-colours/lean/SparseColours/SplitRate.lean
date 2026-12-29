module

public import SparseColours.FiniteSplit

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {a b n m Γ q : ℕ} [NeZero q] {s K T u v : ℝ}
open Real (sqrt exp)

def edgeRate (q : ℕ) [NeZero q] (Γ : ℕ) (s : ℝ) (n : ℕ) :=
  iidMean q Γ n (budget s n) / n

def charge (C : ℝ) (n : ℕ) := C / sqrt n

lemma charge_mul (C : ℝ) (n : ℕ) : charge C n * n = C*sqrt n := by
  by_cases hn : n = 0
  · simp [hn,charge]
  unfold charge
  field_simp
  rw [Real.sq_sqrt (by positivity)]

lemma rate_bound (q : ℕ) [NeZero q] (Γ : ℕ) (s : ℝ) (hn : 2 ≤ n) :
    0 ≤ edgeRate q Γ s n ∧ edgeRate q Γ s n ≤ Γ+1 := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hb := iid_bounds q (budget s n) Γ n hn
  exact ⟨div_nonneg hb.1 (by positivity), (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
    (by linarith only [hb.2,hp])⟩

lemma rate_iff {d : ℝ} (hn : 2 ≤ n) :
    d ≤ edgeRate q Γ s n ↔ d * n ≤ iidMean q Γ n (budget s n) :=
  le_div_iff₀ (by positivity)

lemma rate_floor {d W : ℝ} (hq : LocationBound q Γ K) (hn : 12 ≤ n)
    (h : d*n ≤ (Γ:ℝ)*n+6) (hw : 6 ≤ W)
    (ht : ∀ m : ℕ, m ≤ Γ*n → (m:ℝ) ≤ d*n - W*sqrt n →
      (m:ℝ) ≤ iidMean q Γ n (budget s n) + K*sqrt n) :
    d - charge (W+K+1) n ≤ edgeRate q Γ s n := by
  have hs := sqrtn_one (show 1 ≤ n by omega)
  have h₀ := (iid_bounds q (budget s n) Γ n (by omega)).1
  have h₁ := hq.large
  have h₂ := one_le_mul_of_one_le_of_one_le h₁ hs
  rw [rate_iff (by omega),sub_mul,charge_mul]
  by_cases hl : 0 ≤ d*n - W*sqrt n
  · let m := ⌊d*n - W*sqrt n⌋₊
    have hm : (m:ℝ) ≤ d*n - W*sqrt n := Nat.floor_le hl
    have ha : d*n - W*sqrt n < m+1 := Nat.lt_floor_add_one _
    have he : m ≤ Γ*n := by
      have hh : (m:ℝ) ≤ (Γ:ℝ)*n := by
        linarith only [hm,h,mul_le_mul hw hs zero_le_one (by linarith)]
      exact_mod_cast hh
    linarith only [ha,hs,ht m he hm]
  linarith only [hl,hs,h₀,h₂]


lemma child_bound {d : ℝ} (ha : n ≤ 6*a) (ha' : 2 ≤ a) (hd : d ≤ edgeRate q Γ s a) :
    d*n ≤ (Γ:ℝ)*n+6 := by
  have hx := ((rate_iff ha').mp hd).trans (iid_bounds q (budget s a) Γ a ha').2
  have ht : (n:ℝ) ≤ 6*(a:ℝ) := by exact_mod_cast ha
  apply le_of_mul_le_mul_right _ (show 0 < (a:ℝ) by positivity)
  linear_combination (n:ℝ)*hx + ht

lemma child_reserve {d W : ℝ} (hn : 12 ≤ n) (ha : n ≤ 6*a)
    (hd : d ≤ edgeRate q Γ s a) (hw : 12*K ≤ W) (hk : 0 < K)
    (hm : (m:ℝ) ≤ d*n - W*sqrt n) :
    (m:ℝ)*share a n + 2*K*sqrt n ≤ iidMean q Γ a (budget s a) := by
  apply le_trans _ ((rate_iff (by omega)).mp hd)
  have hp : (0:ℝ) < n := by positivity
  have ht : (n:ℝ) ≤ 6*(a:ℝ) := by exact_mod_cast ha
  have hw' : 2*K*n ≤ W*a := by
    linear_combination (2*K)*ht + (a:ℝ)*hw
  unfold share
  field_simp
  linear_combination (a:ℝ)*hm + sqrt n * hw'

structure SizeControl (C : ℝ) (X : ℕ → ℝ) : Prop where
  pos : 0 < C
  adjacent : ∀ a n : ℕ, a+1=n → 12 ≤ n → X a - charge C n ≤ X n
  balanced : ∀ a b n : ℕ, a+b=n → 12 ≤ n → n ≤ 6*a → n ≤ 6*b →
    ∀ d : ℝ, d ≤ X a → d ≤ X b → d - charge C n ≤ X n

lemma size_control (hq : LocationBound q Γ K) (hs : 0 ≤ s) :
    SizeControl (12*K+Γ+1+K+1) (edgeRate q Γ s) := by
  let W := 12*K+Γ+1
  have hk : 0 < K := zero_lt_one.trans_le hq.large
  have hW : 6 ≤ W := by unfold W; linarith [hq.large,Nat.cast_nonneg (α:=ℝ) Γ]
  have hw : 12*K ≤ W := by unfold W; linarith [Nat.cast_nonneg (α:=ℝ) Γ]
  refine ⟨by positivity,?_,?_⟩
  · intro a n h hn
    have ha : 2 ≤ a := by omega
    let d := edgeRate q Γ s a
    apply rate_floor hq hn (child_bound (by omega) ha le_rfl) hW
    intro m hm hx
    apply adjacent_bound hq hs h hn hm
    apply le_trans _ ((rate_iff (s:=s) ha).mp le_rfl)
    have h₀ := (rate_bound q Γ s ha).2
    have h₁ := mul_le_mul_of_nonneg_right (sqrtn_one (show 1 ≤ n by omega))
      (show 0 ≤ W-K by linarith)
    have hh : (a:ℝ)+1 = n := by exact_mod_cast h
    have h₂ : (Γ:ℝ)+1 ≤ W-K := by unfold W; linarith
    linear_combination hx + h₀ + h₁ + h₂ - d*hh
  · intro a b n h hn ha hb d hd hd'
    apply rate_floor hq hn (child_bound ha (by omega) hd) hW
    intro m hm hx
    exact split_bound hq hs h hn ha hb hm (child_reserve hn ha hd hw hk hx)
      (child_reserve hn hb hd' hw hk hx)

end SparseColours.Occ
