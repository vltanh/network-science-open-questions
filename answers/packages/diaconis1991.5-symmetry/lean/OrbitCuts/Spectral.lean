module

public import OrbitCuts.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace OrbitCuts

/-- Fixed alphabet construction in `lem:copies`. -/
theorem copies (D q b N : ℕ) (hd : 2 ≤ D) (hq : 4 ≤ q) (hb : 0 < b) (hn : 5 ≤ N) :
    ∃ c r : ℕ, 0 < c ∧ 4 ≤ r ∧
      horizontal D q r (c*N) = vertical D r b ∧
      2*D*(q-1)*(c*N) < (q-2)*(r-2)*(c*N) := by
  obtain ⟨d, rfl⟩ : ∃ d, D = d+2 := ⟨D-2, by omega⟩
  let A := (d+2)^2*N
  let t := A*(q-1)
  let c := 2*b*t^d
  have hN : 0 < N := by omega
  have hq' : 0 < q-1 := by omega
  have hA : 5*(d+2) ≤ A := by
    unfold A
    nlinarith [Nat.mul_le_mul_left ((d+2)^2) hn]
  have ht : A ≤ t := Nat.le_mul_of_pos_right _ hq'
  have hc : 0 < c := by
    have ht' : 0 < t := by omega
    unfold c
    positivity
  refine ⟨c,t+1,hc,by omega,?_,?_⟩
  · unfold horizontal vertical
    simp only [Nat.add_sub_cancel]
    unfold c
    rw [pow_add]
    unfold t A
    ring
  · apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
    calc
      _ ≤ 2*(d+2)*(2*(q-2)) := Nat.mul_le_mul_left _ (by omega)
      _ = (q-2)*(4*(d+2)) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

/-- Bound a joint transition eigenvalue in `lem:mode`. -/
theorem mode (D q r a h v : ℝ) (hd : 2 ≤ D) (hq : 4 ≤ q) (hr : 4 ≤ r)
    (ha : 0 ≤ a) (hb : a ≤ 1/2) (hh : h ≤ 1) (hv : v ≤ 1)
    (hm : v ≤ 1/(r-1) ∨ h = 0 ∨ h ≤ 1-q/(D*(q-1))) :
    a*h+(1-a)*v ≤ 1-a*q/(D*(q-1)) := by
  have h₁ : q/(D*(q-1)) ≤ 2/3 := by
    rw [div_le_iff₀ (by nlinarith : 0 < D*(q-1))]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hq)]
  have h₂ : 1/(r-1) ≤ 1/3 := by
    rw [div_le_iff₀ (by linarith : 0 < r-1)]
    linarith
  have ha' : 0 ≤ 1-a := by linarith
  rw [mul_div_assoc]
  have h₃ := mul_le_mul_of_nonneg_left h₁ ha
  rcases hm with hm|hm|hm
  · linarith [mul_le_mul_of_nonneg_left hh ha, mul_le_mul_of_nonneg_left (hm.trans h₂) ha']
  · rw [hm]
    linarith [mul_le_mul_of_nonneg_left hv ha']
  · linarith [mul_le_mul_of_nonneg_left hm ha, mul_le_mul_of_nonneg_left hv ha']

/-- Evaluate a cut through the spectral expansion of its indicator in `thm:indicator`. -/
theorem indicator {X I : Type} [Fintype X] [Fintype I]
    (p : X → ℝ) (P : X → X → ℝ) (S : Finset X) (u : I → X → ℝ) (w c : I → ℝ) (g : ℝ)
    (hs : 0 < mass p S) (ht : mass p S ≤ 1/2) (hg : 0 ≤ g)
    (hp : ∀ x, ∑ y, P x y = 1)
    (hu : ∀ x, (if x ∈ S then (1:ℝ) else 0) = mass p S + ∑ i, c i * u i x)
    (hc : ∀ i, ∑ x ∈ S, p x * u i x = c i)
    (he : ∀ i x, ∑ y, P x y * u i y = w i * u i x)
    (hb : ∀ i, w i ≤ 1-g) :
    g/2 ≤ (∑ x ∈ S, p x * ∑ y ∈ Sᶜ, P x y) / mass p S := by
  have aggregate (d : I → ℝ) :
      (∑ x ∈ S, p x * ∑ i, d i * u i x) = ∑ i, d i * c i := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← hc i, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have norm : ∑ i, c i * c i = mass p S * (1 - mass p S) := by
    rw [← aggregate]
    calc
      _ = ∑ x ∈ S, p x * (1 - mass p S) := by
        refine sum_congr rfl fun x hx => ?_
        have t := hu x
        simp only [hx, ↓reduceIte] at t
        rw [show (∑ i, c i * u i x) = 1 - mass p S by linarith]
      _ = _ := by rw [← sum_mul]; rfl
  have single (x : X) : (∑ y ∈ Sᶜ, P x y) =
      1 - mass p S - ∑ i, w i * c i * u i x := by
    have t : ∑ y ∈ S, P x y = mass p S + ∑ i, w i * c i * u i x := by
      calc
        _ = ∑ y, P x y * (if y ∈ S then (1:ℝ) else 0) := by
          simp [sum_ite_mem]
        _ = ∑ y, (P x y * mass p S + ∑ i, c i * (P x y * u i y)) := by
          refine sum_congr rfl fun y _ => ?_
          rw [hu, mul_add, mul_sum]
          congr 1
          exact sum_congr rfl fun _ _ => by ring
        _ = _ := by
          rw [sum_add_distrib, ← sum_mul, hp, one_mul, sum_comm]
          refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
          rw [← mul_sum, he]
          ring
    have h := sum_compl_add_sum S (P x)
    rw [t, hp] at h
    linarith
  have weighted : (∑ i, w i * c i * c i) ≤ (1-g) * (mass p S * (1-mass p S)) := by
    rw [← norm, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb i) (mul_self_nonneg _)
  simp_rw [single, mul_sub _ (1-mass p S)]
  rw [sum_sub_distrib, aggregate (fun i => w i * c i), ← sum_mul, le_div_iff₀ hs]
  change _ ≤ mass p S * (1-mass p S) - _
  nlinarith [mul_nonneg (mul_nonneg hg hs.le) (sub_nonneg.mpr ht)]

end OrbitCuts
