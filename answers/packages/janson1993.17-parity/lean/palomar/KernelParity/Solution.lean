module

public import KernelParity.Shape

public section
open Finset Function
open KernelParity
open scoped Classical

namespace KernelParityChallenge

theorem strong_iff {n : ℕ} (G : Graph n) :
    Strong G ↔ ∀ i j, Relation.ReflTransGen (fun u v => 0 < G u v) i j := by
  exact KernelParity.strong_iff G

theorem bound {n r : ℕ} {G : Graph n} (h : Kernel r G) :
    n ≤ 2*r ∧ (High G → n < 2*r) := by
  exact KernelParity.bound h

theorem dichotomy {n r : ℕ} {G : Graph n} (hr : 0 < r) (h : Kernel r G) :
    (High G ∨ Low G) ∧ ¬(High G ∧ Low G) := by
  exact KernelParity.dichotomy hr h

theorem split_kernel {n r : ℕ} (G : Graph n) (x : Fin n) (y : Fin (n+1)) :
    Kernel r (expand G x y) ↔ Kernel r G ∧ Mixed G x := by
  exact KernelParity.split_kernel G x y

theorem split_first {n : ℕ} {G : Graph n} {x : Fin n} (y : Fin (n+1))
    (h : Mixed G x) :
    Forced (expand G x y) (y.succAbove x) y ∧
    (First (expand G x y) (y.succAbove x) ↔ First G x) := by
  exact KernelParity.split_first y h

theorem split_weight {n : ℕ} (G : Graph n) (x : Fin n) (y : Fin (n+1)) :
    weight (expand G x y) = weight G := by
  exact KernelParity.split_weight G x y

theorem inverse {n : ℕ} (G : Graph n) (H : Graph (n+1)) (x : Fin n) (y : Fin (n+1)) :
    contract (expand G x y) x y = G ∧
    (Forced H (y.succAbove x) y → expand (contract H x y) x y = H) := by
  exact KernelParity.inverse G H x y

theorem transfer (r n : ℕ) :
    (∑ H ∈ lowSet r (n+1), weight H) =
      (n+1 : ℚ) * ∑ G ∈ highSet r n, weight G := by
  exact KernelParity.transfer r n

theorem recurrence {r : ℕ} (hr : 0 < r) (n : ℕ) :
    mass r (n+1) = highMass r (n+1) + highMass r n := by
  exact KernelParity.recurrence hr n

theorem factor {r : ℕ} (hr : 0 < r) (u : ℚ) :
    (∑ n ∈ range (2*r+1), mass r n * u^n) =
      (1+u) * ∑ n ∈ range (2*r), highMass r n * u^n := by
  exact KernelParity.factor hr u

theorem parity {r : ℕ} (hr : 0 < r) :
    (∑ n ∈ range (2*r+1), (-1 : ℚ)^n * mass r n) = 0 := by
  exact KernelParity.parity hr

theorem high_exists {n r : ℕ} (hn : 0 < n) (hnr : n < 2*r) :
    ∃ G : Graph n, Kernel r G ∧ High G := by
  exact KernelParity.high_exists hn hnr

theorem positive {r d : ℕ} (hd : d < 2*r-1) : 0 < s r d := by
  exact KernelParity.positive hd

theorem shape {r : ℕ} (hr : 0 < r) {z : ℚ} (hz : z ≠ 1) :
    series r z = ∑ d ∈ range (2*r-1),
      s r d * z^(2*r-1-d) / (1-z)^(3*r-d) := by
  exact KernelParity.shape hr hz

end KernelParityChallenge
