module

public import CliqueSubdivisions.ArrivalJoint
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

namespace CliqueSubdivisions.Arrival

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open MeasureTheory

/-- Core counts at the deterministic observation steps, indexed by time and degree. -/
def traceGrid {r k n : ℕ} (D : Fin r → ℕ) (t : Fin k → ℝ) (π : Ordering n) :=
  fun i a => supply (host (reveal π (clockStep n (D a) (t i)))) (D a)

variable {r k : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Enumerate the product in degree order, and in time order for each degree. -/
private lemma enumerate_grid (D : Fin r → ℕ) (t : Fin k → ℝ) (hr : 0 < r) (hk : 0 < k)
    (hD : StrictMono D) (hd : ∀ a, 4 ≤ D a) (ht : StrictMono t) (hp : ∀ i, 0 < t i) :
    ∃ (m : ℕ) (e : Fin r × Fin k ≃ Fin (m+1)),
      Schedule (fun j => D (e.symm j).1) (fun j => t (e.symm j).2) := by
  let m := r*k-1
  have h : r*k = m+1 := (Nat.sub_add_cancel (Nat.mul_pos hr hk)).symm
  let e : Fin r × Fin k ≃ Fin (m+1) := finProdFinEquiv.trans (finCongr h)
  have hv (j : Fin (m+1)) :
      (e.symm j).2.val + k * (e.symm j).1.val = j.val := by
    rw [← finProdFinEquiv_apply_val]
    exact congrArg Fin.val (e.apply_symm_apply j)
  refine ⟨m,e,fun i => hd _,?_,fun i => hp _,?_⟩
  · intro i j hij
    apply hD.monotone
    by_contra! hj
    have hh := Nat.mul_le_mul_left k (show (e.symm j).1.val + 1 ≤ (e.symm i).1.val from hj)
    rw [Nat.mul_succ] at hh
    have h₁ := hv i
    have h₂ := hv j
    have h₃ := (e.symm j).2.isLt
    omega
  intro i j hij he
  have he' := hD.injective he
  have hi := hv i
  rw [he'] at hi
  apply ht.monotone
  have hj := hv j
  omega

/-- A uniform event bound follows by selecting a violating event at each bad index. -/
private lemma uniform_events {Y : Type} [Nonempty Y] (f : ℕ → Y → ℝ)
    (h : ∀ y : ℕ → Y, Tendsto (fun n => f n (y n)) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y, |f n y| ≤ ε := by
  have aux (n : ℕ) : ∃ y, |f n y| ≤ ε → ∀ z, |f n z| ≤ ε := by
    by_cases he : ∀ z, |f n z| ≤ ε
    · exact ⟨Classical.arbitrary _,fun _ => he⟩
    obtain ⟨y,hy⟩ := not_forall.mp he
    exact ⟨y,fun h' => (hy h').elim⟩
  choose y hy using aux
  filter_upwards [Metric.tendsto_nhds.mp (h y) ε hε] with n hn
  rw [Real.dist_eq,sub_zero] at hn
  exact hy n hn.le

/-- The finite grid of degree counts converges uniformly over events. -/
theorem grid_tv (D : Fin r → ℕ) (t : Fin k → ℝ) (hr : 0 < r) (hk : 0 < k)
    (hD : StrictMono D) (hd : ∀ a, 4 ≤ D a) (ht : StrictMono t) (hp : ∀ i, 0 < t i)
    (μ : Measure Ω) (X : ℕ → ℝ → Ω → ℕ)
    (hX : ∀ {m : ℕ} (d : Fin (m+1) → ℕ) (u : Fin (m+1) → ℝ), Schedule d u →
      ∀ E : (Fin (m+1) → ℕ) → Prop, μ.real {ω | E (fun i => X (d i) (u i) ω)} =
        arrivalMass d (increments d u) E) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ E : (Fin k → Fin r → ℕ) → Prop,
      |prob uniformOrder (fun π : Ordering n => E (traceGrid D t π)) -
        μ.real {ω | E (fun i a => X (D a) (t i) ω)}| ≤ ε := by
  obtain ⟨m,e,hs⟩ := enumerate_grid D t hr hk hD hd ht hp
  let d (j : Fin (m+1)) := D (e.symm j).1
  let u (j : Fin (m+1)) := t (e.symm j).2
  let M n j := clockStep n (d j) (u j)
  have hM (j) : Tendsto (fun n => rescaled n (d j) (M n j)) atTop (𝓝 (u j)) :=
    clock_limit (d j) (hs.valid j) _ _ tendsto_const_nhds
  intro ε hε
  refine uniform_events (Y := (Fin k → Fin r → ℕ) → Prop) (fun n E =>
    prob uniformOrder (fun π : Ordering n => E (traceGrid D t π)) -
      μ.real {ω | E (fun i a => X (D a) (t i) ω)}) ?_ ε hε
  intro E
  let G (n : ℕ) (z : Fin (m+1) → ℕ) := E n (fun i a => z (e (a,i)))
  have he (n : ℕ) : arrivalMass d (increments d u) (G n) =
      μ.real {ω | E n (fun i a => X (D a) (t i) ω)} := by
    rw [← hX d u hs]
    simp only [G,d,u,e.symm_apply_apply]
  have hv := joint_tv d u hs M hM G
  simp_rw [he] at hv
  simp only [G,M,d,u,e.symm_apply_apply] at hv
  exact hv

end

end CliqueSubdivisions.Arrival
