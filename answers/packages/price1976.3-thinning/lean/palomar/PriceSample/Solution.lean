module

public import PriceSample.Bounds

public section
open Set Function Topology Filter
open PriceSample
open scoped Classical

namespace PriceSampleChallenge

theorem residual (d : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p < 1) (b : ℝ)
    (x : ℕ → ℝ) (hx : ∃ C : ℝ, ∀ n, x n ∈ Icc 0 C) (j : ℕ) :
    HasSum (fun i => weight (1-p) (j+1+d) i * errorTerm d p b x (j+i))
      ((j+1 : ℝ)*raw d p x j - p*(j+1+b)*raw d p x (j+1)) := by
  exact PriceSample.residual d hp hp' b x hx j

theorem whole {d : ℕ} {p c : ℝ} {x : ℕ → ℝ} (hp : 0 < p) (hp' : p < 1)
    (hd : (d : ℝ) < c) (hx : Profile c x) (j : ℕ) :
    c < fit (sample d p x) j ∧ fit (sample d p x) (j+1) < fit (sample d p x) j ∧
      fit (sample d p x) j ≤ c + (1-p)*c*(c-d)/(p*(j+2+c)) := by
  exact PriceSample.whole hp hp' hd hx j

theorem limitFit {d : ℕ} {p c : ℝ} {x : ℕ → ℝ} (hp : 0 < p) (hp' : p < 1)
    (hd : (d : ℝ) < c) (hx : Profile c x) :
    Tendsto (fit (sample d p x)) atTop (𝓝 c) := by
  exact PriceSample.limitFit hp hp' hd hx

theorem turn {d : ℕ} {p c : ℝ} {x : ℕ → ℝ} (hp : 0 < p) (hp' : p < 1)
    (hd : (d : ℝ) ≤ c) (hc : 0 < c) (hx : Profile c x) {M j : ℕ} (hj : j+4 ≤ M)
    (h : fit (sample d p (cut M x)) j ≤ fit (sample d p (cut M x)) (j+1)) :
    fit (sample d p (cut M x)) (j+1) < fit (sample d p (cut M x)) (j+2) := by
  exact PriceSample.turn hp hp' hd hc hx hj h

theorem terminal (d : ℕ) {p c : ℝ} {x : ℕ → ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hc : 0 < c) (hx : Profile c x) (j : ℕ) :
    let y := sample d p (cut (j+3) x)
    let r : ℝ := j+2
    let a := r+d
    let S := y (j+1) / y (j+2)
    let h := (1-p)/p
    let F := (2*r+d)*S + a*(r*S-1)
    let Q := a*(r+1)*(a+1)
    0 < S ∧ fit y (j+1) = c + (c + r*(a+1))*h ∧
      S*(fit y (j+1) - fit y j) = F*h - Q*h^2/2 ∧ Q*h < F := by
  exact PriceSample.terminal d hp hp' hc hx j

theorem identify (d : ℕ) {p c p' c' : ℝ} {x x' : ℕ → ℝ} (hp : 0 < p) (hu : p ≤ 1)
    (hc : 0 < c) (hx : Profile c x) (hp' : 0 < p') (hu' : p' ≤ 1)
    (hc' : 0 < c') (hx' : Profile c' x') (j : ℕ)
    (h : ∀ k ∈ ({j, j+1} : Set ℕ),
      fit (sample d p (cut (j+3) x)) k = fit (sample d p' (cut (j+3) x')) k) :
    p = p' ∧ c = c' := by
  exact PriceSample.identify d hp hu hc hx hp' hu' hc' hx' j h

theorem finiteGap (d : ℕ) {p c : ℝ} {x : ℕ → ℝ} (hp : 0 < p) (hu : p < 1)
    (hc : 0 < c) (hx : Profile c x) (j : ℕ) :
    fit (sample d p (cut (j+3) x)) j < fit (sample d p (cut (j+3) x)) (j+1) := by
  exact PriceSample.finiteGap d hp hu hc hx j

theorem noShift {d : ℕ} {p c : ℝ} {x : ℕ → ℝ} (hp : 0 < p) (hu : p < 1)
    (hd : (d : ℝ) < c) (hx : Profile c x) :
    (¬ ∃ b, ∀ i, fit (sample d p x) i = b) ∧
    ∀ M : ℕ, 3 ≤ M → ¬ ∃ b, ∀ i, i+1 < M → fit (sample d p (cut M x)) i = b := by
  exact PriceSample.noShift hp hu hd hx

theorem levelProfile {c : ℝ} {x : ℕ → ℝ} (hc : 0 < c) (hx : Profile c x) (k : ℕ) :
    Profile (c+k) (level x k) := by
  exact PriceSample.levelProfile hc hx k

theorem productIdentity (d : ℕ) {c : ℝ} {x : ℕ → ℝ} (hc : 0 < c)
    (hx : Profile c x) (j : ℕ) :
    product (fun i => weight 1 (j+d) i * x (j+i)) (rise (c-1)) =
    product (fun i => rise (c-d) i * level x i j) (rise (j+d)) := by
  exact PriceSample.productIdentity d hc hx j

theorem shifts {d : ℕ} {c p : ℝ} {x : ℕ → ℝ}
    (hc : 1 < c) (hd : (d : ℝ) < c) (hp : 0 < p) (hu : p < 1)
    (hx : Profile c x) (j : ℕ) :
    let N := ∑' i, rise (c-1) i * (1-p)^i
    0 < N ∧ (∀ i, 0 < rise (c-d) i * (1-p)^i) ∧
      HasSum (fun i => rise (c-d) i * (1-p)^i * level x i j)
        (sample d p x j * N) := by
  exact PriceSample.shifts hc hd hp hu hx j

theorem finiteAbove {d : ℕ} {p c : ℝ} {x : ℕ → ℝ}
    (hp : 0 < p) (hu : p < 1) (hd : (d : ℝ) ≤ c) (hc : 0 < c)
    (hx : Profile c x) {M j : ℕ} (hj : j+2 ≤ M) :
    c < fit (sample d p (cut M x)) j := by
  exact PriceSample.finiteAbove hp hu hd hc hx hj

theorem marked (n j : ℕ) (p : ℝ) :
    (j+1 : ℝ) * (((n+1).choose (j+1) : ℝ)*p^(j+1)*(1-p)^(n-j)) =
      p*(n+1)*((n.choose j : ℝ)*p^j*(1-p)^(n-j)) := by
  exact PriceSample.marked n j p

end PriceSampleChallenge
