module

public import BalancedExchange.Allocation

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]
  {p q : V → B} {L C : Finset (Finset V)} {S T : Finset V} {i j : B} {u v : V}
  {c : Finset V → ℝ} {h : V → B → ℝ} {π : B → ℝ} {τ : Finset V → B → ℝ}
  {E : Type} [Fintype E] [DecidableEq E] {r : E → B} {n : ℕ}
  {w : V → V → ℝ} {z : V → E → ℝ} {k : E → E → ℝ} {a : V → ℝ}

variable {x y : V ⊕ E → B} {R : Finset (E → B)}

omit [DecidableEq V] [DecidableEq E] [Fintype B] in
theorem representative (cover : Covers R n) (hy : Balanced y n) :
    ∃ r ∈ R, (∀ i, #(block r i) ≤ n) ∧ ∃ q : V → B, ∃ σ : Equiv.Perm B,
      Balanced (Sum.elim q r) n ∧ y = σ ∘ Sum.elim q r := by
  let u (v : V) := y (Sum.inl v)
  let e (v : E) := y (Sum.inr v)
  have eq : y = Sum.elim u e := by funext v; cases v <;> rfl
  have fits (i : B) : #(block e i) ≤ n := by
    have sz := hy i
    rw [eq, joined_size] at sz
    omega
  obtain ⟨r, hr, σ, er⟩ := cover e fits
  let q := σ.symm ∘ u
  have lab : y = σ ∘ Sum.elim q r := by
    rw [eq, er]
    funext v
    cases v <;> simp [q]
  have good : Balanced (Sum.elim q r) n := by
    have h := rename_size hy σ.symm
    rw [lab] at h
    simpa [Function.comp_def] using h
  refine ⟨r, hr, fun i => ?_, q, σ, good, lab⟩
  have sz := good i
  rw [joined_size] at sz
  omega

omit [DecidableEq E] in
theorem price_exists (rep : Represents w a L c) (lam : Hierarchy L)
    (nn : ∀ S ∈ L, 0 ≤ c S) (hx : Balanced x n) (fits : ∀ i, #(block r i) ≤ n) (z : V → E → ℝ) :
    ∃ p π τ, Balanced (Sum.elim p r) n ∧ Certificate L c (residualFee a z r n) p π τ := by
  classical
  let valid := (univ : Finset (V → B)).filter fun p => Balanced (Sum.elim p r) n
  obtain ⟨p₀, ok⟩ := feasible hx fits
  let k : E → E → ℝ := fun _ _ => 0
  obtain ⟨p, hp, best⟩ := valid.exists_min_image (fun p => cut (combined w z k) (Sum.elim p r))
    ⟨p₀, mem_filter.mpr ⟨mem_univ _, ok⟩⟩
  have bal := (mem_filter.mp hp).2
  obtain ⟨π, τ, cert⟩ := (grouped_price rep lam nn bal z k).mpr
    (fun q hq => best q (mem_filter.mpr ⟨mem_univ _, hq⟩))
  exact ⟨p, π, τ, bal, cert⟩

omit [DecidableEq E] in
/-- To certify a global optimum, compare with one priced assignment
    per feasible grouping of the exceptional vertices. See `thm:grouping`. -/
theorem global_certificate (rep : Represents w a L c) (lam : Hierarchy L)
    (nn : ∀ S ∈ L, 0 ≤ c S) (hx : Balanced x n) (cover : Covers R n)
    (z : V → E → ℝ) (k : E → E → ℝ) :
    (∀ y : V ⊕ E → B, Balanced y n → cut (combined w z k) x ≤ cut (combined w z k) y) ↔
      ∀ r ∈ R, (∀ i, #(block r i) ≤ n) → ∃ p π τ, Balanced (Sum.elim p r) n ∧
        Certificate L c (residualFee a z r n) p π τ ∧
        cut (combined w z k) x ≤ cut (combined w z k) (Sum.elim p r) := by
  constructor
  · intro opt r _ fits
    obtain ⟨p, π, τ, hp, cert⟩ := price_exists rep lam nn hx fits z
    exact ⟨p, π, τ, hp, cert, opt _ hp⟩
  · intro tests y hy
    obtain ⟨r, hr, fits, q, σ, hq, eq⟩ := representative cover hy
    obtain ⟨p, π, τ, hp, cert, le⟩ := tests r hr fits
    rw [eq, rename_cut]
    exact le.trans ((grouped_price rep lam nn hp z k).mp ⟨π, τ, cert⟩ q hq)

end BalancedExchange
