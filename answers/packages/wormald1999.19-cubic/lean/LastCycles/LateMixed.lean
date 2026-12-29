module

public import LastCycles.TotalSize

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}
variable {L : List ℕ} {S : ℝ} {p : Fin l ↪ V}
open Filter Topology

variable {K : ℝ} {P Q : Graph V → ℝ}

lemma runTo_compare (hg : Valid d univ G) (i : ℕ) (S x : ℝ)
    (h : ∀ G J, Valid d univ G → Valid d univ J → (∀ a b, G a b → J a b) →
      P G ≤ Q J) : runTo d P S i G x ≤ run d Q i G := by
  induction i generalizing G x with
  | zero => exact h _ _ hg hg (fun _ _ => id)
  | succ i ih =>
    rw [runTo]
    split
    · rename_i hh
      rw [run,ite_eq_left hh.1]
      exact div_le_div_of_nonneg_right (sum_le_sum fun _ hp => ih (hg.link hp) _)
        (by positivity)
    have hh := run_upper (f:=fun _ => P G) (g:=Q) hg (fun J hj => h G J hg hj) (i+1)
    rwa [run_const] at hh

lemma prefix_sub (d n : ℕ) (S : ℝ) (P Q : Graph (Fin n) → ℝ) :
    prefixAvg d n S (fun G => P G - Q G) = prefixAvg d n S P - prefixAvg d n S Q :=
  runTo_sub _ _ _ _ _ _ _

def prefixFactorial (d n : ℕ) (S : ℝ) (L : List ℕ) :=
  prefixAvg d n S (fun G => factorialProduct G L)

def gapSize (d n : ℕ) (S : ℝ) (L : List ℕ) :=
  run d (fun G : Graph (Fin n) => totalSize G L) (d*n/2) emptyGraph -
    prefixAvg d n S (fun G => totalSize G L)

lemma size_small (hd : 2 ≤ d) (hl : validList L) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℕ in atTop, ∀ᶠ n : ℕ in atTop, gapSize d n S L ≤ ε := by
  induction L with
  | nil =>
    intro ε hε
    simp [gapSize,totalSize,run_const,prefixAvg,runTo_const,hε.le]
  | cons l L ih =>
    intro ε hε
    obtain ⟨hl₁,hl₂⟩ := valid_cons.mp hl
    have hε' : 0 < ε/2 := by positivity
    filter_upwards [ih hl₂ _ hε',lateMoments d l 1 hd hl₁ _ hε'] with S h₁ h₂
    filter_upwards [h₁,h₂] with n hn hm
    have hx := (abs_le.mp hm).2
    simp only [gapSize,total_cons,run_plus,run_const,prefixAvg,runTo_plus,runTo_const,
      earlyMoment,finalMoment,pow_one] at hx hn ⊢
    linarith

lemma compare_abs (s : Valid d univ G) (i : ℕ) (S x : ℝ) (P Q : Graph V → ℝ)
    (a : ℝ) (D : Graph V → ℝ)
    (h : ∀ G J, Valid d univ G → Valid d univ J → (∀ a b, G a b → J a b) →
      |P J - P G| ≤ a * (Q J - Q G) + D J) :
    |run d P i G - runTo d P S i G x| ≤
      a * (run d Q i G - runTo d Q S i G x) + run d D i G := by
  have hl := runTo_compare (P:=fun J => P J + a * Q J)
    (Q:=fun J => P J + (a * Q J + D J)) s i S x (fun G J hg hj he => by
      linarith [(abs_le.mp (h G J hg hj he)).1])
  have hu := runTo_compare (P:=fun J => (-1) * P J + a * Q J)
    (Q:=fun J => (-1)*P J + (a * Q J + D J)) s i S x (fun G J hg hj he => by
      linarith [(abs_le.mp (h G J hg hj he)).2])
  rw [abs_le]
  simp only [runTo_plus,runTo_scale,run_plus,run_scale] at hl hu
  constructor <;> linarith

lemma mixed_distance (d n : ℕ) (S : ℝ) (L : List ℕ) (hK : 0 < K) :
    |mixed d n L - prefixFactorial d n S L| ≤
      (K+1)^L.length * gapSize d n S L + 2/K * sizeMoment d n (L.length+1) L := by
  have h := compare_abs (empty_valid (V:=Fin n) d univ) (d*n/2) S 0
    (fun G => factorialProduct G L) (fun G => totalSize G L) ((K+1)^L.length)
    (fun G => 2/K * totalSize G L ^ (L.length+1)) (fun _ _ _ _ h => factorial_difference L h hK)
  rwa [run_scale _ _ _ (fun G => totalSize G L ^ (L.length+1))] at h

lemma late_mixed (hd : 2 ≤ d) (hl : validList L) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      |mixed d n L - prefixFactorial d n S L| ≤ ε := by
  intro ε hε
  obtain ⟨C,hC,hb⟩ := total_bound hd hl (L.length+1)
  let K := 4*C/ε
  have hK : 0 < K := by unfold K; positivity
  let B := (K+1)^L.length
  have hB : 0 < B := by unfold B; positivity
  have h₁ : 2/K*C = ε/2 := by unfold K; field_simp; norm_num
  have h₂ : B * (ε/2/B) = ε/2 := mul_div_cancel₀ _ hB.ne'
  filter_upwards [size_small hd hl (ε/2/B) (by positivity)] with S hS
  filter_upwards [hS] with n hn
  exact (mixed_distance _ _ _ _ hK).trans ((add_le_add (mul_le_mul_of_nonneg_left hn hB.le)
    (mul_le_mul_of_nonneg_left (hb n) (by positivity : 0 ≤ 2/K))).trans (by linarith))

end LastCycles
