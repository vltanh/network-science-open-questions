module

public import FringeLaw.Tail

public section
open Finset Filter Topology
open FringeLaw
open scoped Classical

namespace FringeLawChallenge

theorem rateBounds (k : ℕ) :
    1 / 7 ≤ rate k ∧ (k ≠ 0 → rate k < k) := by
  exact FringeLaw.rateBounds k

theorem increasing : StrictMono rate := by
  exact FringeLaw.increasing

theorem slope :
    Tendsto (fun k : ℕ => rate (k+1) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
  exact FringeLaw.slope

theorem creditRule (k : ℕ) :
    rate k * (1 + credit (k + 1) - credit k) = credit k := by
  exact FringeLaw.creditRule k

theorem childSum (m : ℕ) :
    ∑ j ∈ range m, discount (j + 1) = 1 / 4 - 1 / (4 * level m) := by
  exact FringeLaw.childSum m

theorem defective : HasSum (fun j : ℕ => discount (j + 1)) (1 / 4) := by
  exact FringeLaw.defective

theorem oneJump {n : ℕ} (x : State n) :
    transfer x (fun y => 1 + 4 / 3 * stock y) = 4 / 3 * stock x := by
  exact FringeLaw.oneJump x

theorem horizon (m : ℕ) {n : ℕ} (x : State n) :
    ∑ k ∈ range m, survival k x ≤ 1 + 4 / 3 * stock x := by
  exact FringeLaw.horizon m x

theorem hazard (k : ℕ) {n : ℕ} (x : State n) :
    0 ≤ survival k x - survival (k+1) x ∧
    ((n : ℝ) + k) * (survival k x - survival (k+1) x) ≤ 7 * survival k x := by
  exact FringeLaw.hazard k x

theorem integrable :
    Summable tail ∧ ∑' k, tail k ≤ 4 / 3 := by
  exact FringeLaw.integrable

theorem distribution :
    (∀ k, 0 ≤ mass k) ∧ HasSum mass 1 := by
  exact FringeLaw.distribution

theorem monotoneDecay (b : ℕ → ℝ) (hn : ∀ k, 0 ≤ b k)
    (hd : Antitone b) (hs : Summable b) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * b k) atTop (𝓝 0) := by
  exact FringeLaw.monotoneDecay b hn hd hs

theorem noSquare :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1)^2 * mass k) atTop (𝓝 0) := by
  exact FringeLaw.noSquare

end FringeLawChallenge
