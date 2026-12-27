module

public import BalancedBlocks.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public section
open Finset Module Filter
open scoped Classical Topology
noncomputable section

namespace BalancedBlocks

variable {V E C : Type} [Fintype V] [Fintype E] [Fintype C]

theorem zero_squares {f : C → ℝ} (h : ∑ i, f i * f i = 0) : ∀ i, f i = 0 := by
  intro i
  have hz := (sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (f j)).1 h i (mem_univ i)
  exact (mul_eq_zero.mp hz).elim id id

variable {Z : Submodule ℝ (C → ℝ)} {w y : C → ℝ} {P Q : C → C → ℝ}

theorem Response.symm (p : Response Z w P) (i j : C) : P i j = P j i := by
  rw [← (p j).2 _ (p i).1, ← (p i).2 _ (p j).1]
  exact sum_congr rfl fun k _ => by ring

theorem Response.ext (p : Response Z w P) (q : Response Z w Q) (pos : ∀ j, 0 < w j) :
    P = Q := by
  funext i j
  let d := P i - Q i
  have hd : d ∈ Z := Z.sub_mem (p i).1 (q i).1
  have hz : ∑ k, w k * (d k) ^ 2 = 0 := calc
    _ = ∑ k, w k * P i k * d k - ∑ k, w k * Q i k * d k := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by simp only [d, Pi.sub_apply]; ring
    _ = 0 := by rw [(p i).2 d hd, (q i).2 d hd, sub_self]
  have h := (sum_eq_zero_iff_of_nonneg fun k _ =>
    mul_nonneg (pos k).le (sq_nonneg (d k))).1 hz j (mem_univ j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (pos j).ne'))

private theorem response_difference (p : Response Z w P) (q : Response Z y Q)
    (hp : ∀ i, P i i = 1) (hq : ∀ i, Q i i = 1) (j : C) :
    ∑ i, w i * P i j * (P i j - Q i j) = 0 := by
  simp_rw [fun i => p.symm i j, fun i => q.symm i j, mul_sub, sum_sub_distrib]
  rw [(p j).2 _ (p j).1, (p j).2 _ (q j).1, hp, hq, sub_self]

private theorem response_rigid (p : Response Z w P) (q : Response Z y Q)
    (hp : ∀ i, P i i = 1) (hq : ∀ i, Q i i = 1)
    (pw : ∀ i, 0 < w i) (py : ∀ j, 0 < y j) : P = Q := by
  have hz : ∑ i, ∑ j, w i * y j * (P i j - Q i j) ^ 2 = 0 := calc
    _ = (∑ j, y j * ∑ i, w i * P i j * (P i j - Q i j)) +
        (∑ i, w i * ∑ j, y j * Q j i * (Q j i - P j i)) := by
      simp only [mul_sum]
      conv_rhs => lhs; rw [sum_comm]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [p.symm j i, q.symm j i]
      ring
    _ = 0 := by simp [response_difference p q hp hq, response_difference q p hq hp]
  have hn (i j : C) : 0 ≤ w i * y j * (P i j - Q i j) ^ 2 :=
    mul_nonneg (mul_pos (pw i) (py j)).le (sq_nonneg _)
  funext i j
  have h := (sum_eq_zero_iff_of_nonneg fun a _ =>
    sum_nonneg fun b _ => hn a b).1 hz i (mem_univ i)
  have h' := (sum_eq_zero_iff_of_nonneg fun b _ => hn i b).1 h j (mem_univ j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp h').resolve_left (mul_pos (pw i) (py j)).ne'))

private theorem form_eq (p : Response Z w P) (q : Response Z y P)
    (u v : C → ℝ) (hu : u ∈ Z) (hv : v ∈ Z) :
    ∑ i, w i * u i * v i = ∑ i, y i * u i * v i := calc
  _ = ∑ i, w i * u i * ∑ j, y j * P i j * v j :=
    sum_congr rfl fun i _ => by rw [(q i).2 v hv]
  _ = ∑ j, y j * (∑ i, w i * P j i * u i) * v j := by
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [p.symm i j]; ring
  _ = _ := sum_congr rfl fun j _ => by rw [(p j).2 u hu]

private theorem recover (T : Template Z)
    (h : ∀ u v, u ∈ Z → v ∈ Z → ∑ i, w i * u i * v i = ∑ i, y i * u i * v i) :
    w = y := by
  funext i
  obtain ⟨u, hu, v, hv, iso⟩ := T.isolate i
  simpa [mul_assoc, iso] using h u v hu hv

/-- The positive shape on a template is unique. See `thm:shape`. -/
theorem shape_unique (Z : Submodule ℝ (C → ℝ)) (T : Template Z) (w y : C → ℝ)
    (hw : Shape Z w) (hy : Shape Z y) : w = y := by
  obtain ⟨pw, P, p, hp⟩ := hw
  obtain ⟨py, Q, q, hq⟩ := hy
  obtain rfl := response_rigid p q hp hq pw py
  exact recover T (form_eq p q)

private def bilinear (Z : Submodule ℝ (C → ℝ)) :
    (C → ℝ) →ₗ[ℝ] Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ where
  toFun w :=
    { toFun := fun u =>
        { toFun := fun v => ∑ i, w i * u.val i * v.val i
          map_add' := by intros; simp [mul_add, sum_add_distrib]
          map_smul' := by intros; simp [mul_sum, mul_left_comm] }
      map_add' := by intros; ext; simp [mul_add, add_mul, sum_add_distrib]
      map_smul' := by intros; ext; simp [mul_sum, mul_left_comm, mul_assoc] }
  map_add' := by intros; ext; simp [add_mul, sum_add_distrib]
  map_smul' := by intros; ext; simp [mul_sum, mul_assoc]

/-- The cycle rank bounds the number of colours. See `thm:size`. -/
theorem size_bound (Z : Submodule ℝ (C → ℝ)) (T : Template Z) :
    Fintype.card C ≤ (finrank ℝ Z) ^ 2 := by
  have inj : Function.Injective (bilinear Z) := by
    intro w y h
    refine recover T fun u v hu hv => ?_
    exact congrArg (fun f : Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ => f ⟨u, hu⟩ ⟨v, hv⟩) h
  simpa [finrank_linearMap, pow_two] using LinearMap.finrank_le_finrank_of_injective inj

/-- There are finitely many templates with shapes on any finite colour set. See `thm:finite`. -/
theorem finite_menu (C : Type) [Fintype C] :
    {p : Submodule ℝ (C → ℝ) × (C → ℝ) | Template p.1 ∧ Shape p.1 p.2}.Finite := by
  have hs : {u : C → ℝ | Signed u}.Finite := by
    let t : C → Set ℝ := fun _ => {0, 1, -1}
    have h : ∀ i, (t i).Finite := fun i => by simp [t]
    exact (Set.Finite.pi h).subset fun f hf i _ => by simpa [t] using hf i
  have hsp := hs.powerset.image (Submodule.span ℝ)
  refine Set.Finite.of_finite_image (f := Prod.fst) (hsp.subset ?_) ?_
  · rintro _ ⟨⟨Z, w⟩, ⟨T, _⟩, rfl⟩
    exact ⟨{z | z ∈ Z ∧ Signed z}, fun _ h => h.2, T.generated.symm⟩
  · rintro ⟨Z, w⟩ ⟨T, hw⟩ ⟨Y, y⟩ ⟨_, hy⟩ (h : Z = Y)
    subst Y
    exact Prod.ext rfl (shape_unique Z T w y hw hy)

end BalancedBlocks
