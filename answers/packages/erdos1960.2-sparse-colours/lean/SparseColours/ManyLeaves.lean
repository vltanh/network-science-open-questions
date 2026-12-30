module

public import SparseColours.ReservedSlots
public import SparseColours.TransferMean

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Shift

open SparseColours.Occ

open Real (exp)

lemma mean_linear {G D M n t : ℕ} (hn : 4 ≤ n) (hm : M ≤ G*n) (ht : n ≤ D*t)
    (e : Fin t ↪ Fin M) :
    (1/(((D:ℝ)+1)*exp (4*G)))*n ≤
      avg (fun w : Fin M → Pair (Fin n) => ((eligible e w).card:ℝ)) := by
  have hn' : 4 ≤ Fintype.card (Fin n) := by simpa
  rw [mean_count (by omega),div_mul_eq_mul_div,one_mul]
  have hd := decay_bound (Γ:=G) hn' (m:=M-1) (by rw [Fintype.card_fin]; omega)
  have h : (n:ℝ) ≤ ((D:ℝ)+1)*t := by
    exact_mod_cast (show n ≤ (D+1)*t by rw [Nat.add_mul]; omega)
  rw [div_le_iff₀ (by positivity)]
  apply h.trans
  linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ ((D:ℝ)+1)*t by positivity)]

/-- A fixed positive proportion of the reserved positions supply oriented leaves,
except on a set of exponentially small simple-word probability. -/
theorem many_leaves (D Γ : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, n ≤ D*t → t ≤ Γ*n →
      ∃ b : ℕ, c*n ≤ b ∧ b ≤ t ∧
        2 * avg (fun ω : Fresh (Fin n) (Γ*n+t) =>
            if (eligible (Fin.natAddEmb (Γ*n)) ω.val).card < b then (1:ℝ) else 0) ≤
          exp (-c*n) := by
  let G := 2*Γ+1
  have hG : (0:ℝ) < G := by unfold G; positivity
  let a : ℝ := 1/(((D:ℝ)+1)*exp (4*G))
  have ha : 0 < a := by unfold a; positivity
  let s := min (1/6) (a/(72*G))
  have hs : 0 < s := by unfold s; positivity
  have hs' : 72*(G:ℝ)*s ≤ a := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let c := min (a/4) (s*a/8)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  obtain ⟨N,hN⟩ := exists_nat_ge ((1+8*(G:ℝ)^2)/c)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 4,
    eventually_ge_atTop (2*G+2)] with n hn hn' hΓ t ht ht'
  have hcn : 1 + 8*(G:ℝ)^2 ≤ c*n := by
    rw [mul_comm c]
    exact (div_le_iff₀ hc).mp (hN.trans (Nat.cast_le.mpr hn))
  have h1 : 1 ≤ c*n := by linarith only [hcn,sq_nonneg (G:ℝ)]
  let M := Γ*n+t
  have hm : M ≤ G*n := by unfold M G; rw [Nat.add_mul,Nat.mul_assoc]; omega
  let e : Fin t ↪ Fin M := Fin.natAddEmb (Γ*n)
  let b := ⌈c*n⌉₊
  have hb : (b:ℝ) ≤ a*n/2 := by
    have h2 : c*n ≤ a/4*n := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    linarith only [h2,h1,Nat.ceil_lt_add_one (show 0 ≤ c*n by positivity)]
  have hmean : a*n ≤ avg (fun w : Fin M → Pair (Fin n) => ((eligible e w).card:ℝ)) :=
    mean_linear hn' hm ht e
  have hn2 : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have := pair_nonempty hn2
  have hbt : b ≤ t := by
    have hv (w : Fin M → Pair (Fin n)) : ((eligible e w).card:ℝ) ≤ t := by
      exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin t)
    have hw := hmean.trans (avg_le hv)
    rw [avg_const] at hw
    apply Nat.cast_le (α:=ℝ) |>.mp
    linarith only [hw,hb,Nat.cast_nonneg t (α:=ℝ)]
  refine ⟨b,Nat.le_ceil _,hbt,?_⟩
  let f := fun w : Fin M → Pair (Fin n) =>
    if (eligible e w).card < b then (1:ℝ) else 0
  have hf : ∀ w, 0 ≤ f w := by intro w; unfold f; split <;> norm_num
  have hd : avg f ≤ exp (-(s*a/4)*n) := by
    have h := lower_deviation (changes e) hs (min_le_left _ _) hs'
      (by exact_mod_cast hm : (M:ℝ) ≤ G*(n:ℝ)) hmean hb
    simpa only [Nat.cast_lt,f] using h
  have hM : M ≤ lengthAll (Fin n) := by
    unfold lengthAll
    rw [Fintype.card_fin]
    exact hm.trans (many_edges hΓ).le
  have htau : avg (fun ω : Fresh (Fin n) M => f ω.val) ≤ penalty G * avg f := by
    convert! fresh_avg hn2 (Γ:=G) (by rw [Fintype.card_fin]; exact hm) hM hf using 1
    congr!
  have hbd : 2 * penalty G ≤ exp (c*n) := by
    refine le_trans ?_ (Real.exp_monotone hcn)
    rw [Real.exp_add,penalty]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp 1] : (2:ℝ) ≤ exp 1) (Real.exp_pos _).le
  change 2 * avg (fun ω : Fresh (Fin n) M => f ω.val) ≤ _
  refine (mul_le_mul_of_nonneg_left htau (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul hbd hd (avg_nonneg hf) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right (show c ≤ s*a/8 from min_le_right _ _)
    (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end SparseColours.Shift
