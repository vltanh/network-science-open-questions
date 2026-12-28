module

public import FiniteSpectrum.Minimum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiniteSpectrum

variable {X : Type} [Fintype X] {P : Kernel X} {μ : X → ℝ}

lemma nonsingular {a x y u v : ℝ} (hx : ¬(x = a ∧ y = 0))
    (he : a * (u-0) = x*u-y*v) (hf : a * (v-0) = y*u+x*v) :
    u = 0 ∧ v = 0 := by
  have hn : 0 < (a-x)^2 + y^2 := by
    by_cases h : x = a
    · have hz : y ≠ 0 := fun hy => hx ⟨h,hy⟩
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hz)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h)))
        (sq_nonneg _)
  constructor
  · apply (mul_eq_zero.mp (show ((a-x)^2 + y^2) * u = 0 from ?_)).resolve_left hn.ne'
    linarith only [congrArg (fun t => (a-x)*t) he,congrArg (fun t => y*t) hf]
  · apply (mul_eq_zero.mp (show ((a-x)^2 + y^2) * v = 0 from ?_)).resolve_left hn.ne'
    linarith only [congrArg (fun t => (a-x)*t) hf,congrArg (fun t => y*t) he]

lemma forward (hp : Stationary P μ) {f g : X → ℝ} {a x y : ℝ}
    (he : ∀ i, a * (f i - P f i) = x * f i + y * g i) (j : X) :
    a * (P f j - P (P f) j) = x * P f j + y * P g j := by
  have e : (fun i => a*f i + (-a)*P f i) = (fun i => x*f i + y*g i) :=
    funext fun i => by linarith [he i]
  have h := congrArg (fun u => P u j) e
  simp only [hp.add,hp.mul] at h
  linarith

lemma centeredKernel [Nontrivial X] {d : ℕ} (hp : Stationary P μ) (hf : forgets P d) :
    ∃ f, avg μ f = 0 ∧ (∃ i, f i ≠ 0) ∧ ∀ i, P f i = 0 := by
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  let g := fun i => spot y i - μ y
  have hg : avg μ g = 0 := by
    simp only [avg,g,mul_sub,sum_sub_distrib,← sum_mul,hp.norm]
    simp [spot]
  have hz (i : X) : (P^[d] g) i = 0 := (equilibrium hp hf g i).trans hg
  clear hf
  induction d with
  | zero =>
    have h := hz x
    simp [g,spot,hxy] at h
    exact ((hp.pos y).ne' h).elim
  | succ d ih =>
    by_cases h : ∀ i, P^[d] g i = 0
    · exact ih h
    · push Not at h
      refine ⟨P^[d] g,(hp.iter g d).trans hg,h,?_⟩
      simpa only [Function.iterate_succ_apply'] using hz

/-- Identify the complex spectrum on the mean-zero space after finite forgetting. `thm:point` -/
theorem spectralPoint {X : Type} [Fintype X] [Nontrivial X]
    {P : Kernel X} {μ : X → ℝ} {d : ℕ} (hp : Stationary P μ)
    (hf : forgets P d) (a x y : ℝ) :
    mode P μ a x y ↔ x = a ∧ y = 0 := by
  constructor
  · rintro ⟨f,g,hf₀,hg₀,hne,he,hi⟩
    by_contra h
    have hn (t : ℕ) : (∃ i, (P^[t] f) i ≠ 0 ∨ (P^[t] g) i ≠ 0) ∧
        (∀ i, a * (P^[t] f i - P (P^[t] f) i) = x * P^[t] f i - y * P^[t] g i) ∧
        (∀ i, a * (P^[t] g i - P (P^[t] g) i) = y * P^[t] f i + x * P^[t] g i) := by
      induction t with
      | zero => exact ⟨hne,he,hi⟩
      | succ t ih =>
        simp only [Function.iterate_succ_apply']
        obtain ⟨⟨i,hni⟩,h₁,h₂⟩ := ih
        refine ⟨⟨i,?_⟩,?_,?_⟩
        · by_contra! hu
          have hu₁ := h₁ i
          have hu₂ := h₂ i
          rw [hu.1] at hu₁
          rw [hu.2] at hu₂
          obtain ⟨h₃,h₄⟩ := nonsingular h hu₁ hu₂
          simp [h₃,h₄] at hni
        · intro j
          have h' := forward hp (f := P^[t] f) (g := P^[t] g) (a := a) (x := x)
            (y := -y) (by intro i; linarith [h₁ i]) j
          linarith
        · intro j
          have h' := forward hp (f := P^[t] g) (g := P^[t] f) (a := a) (x := x)
            (y := y) (by intro i; linarith [h₂ i]) j
          linarith
    obtain ⟨i,hni⟩ := (hn d).1
    simp [equilibrium hp hf,hf₀,hg₀] at hni
  · rintro ⟨rfl,rfl⟩
    obtain ⟨f,hf₀,⟨i,hi⟩,hf₁⟩ := centeredKernel hp hf
    exact ⟨f,fun _ => 0,hf₀,by simp [avg],⟨i,.inl hi⟩,by simp [hf₁],by simp [hp.const]⟩

/-- Check the independent restart endpoint. `lem:restart` -/
theorem restartUnit {X : Type} [Fintype X] [Nontrivial X]
    {μ : X → ℝ} (hp : ∀ x, 0 < μ x) (hn : ∑ x, μ x = 1) :
    Stationary (restart μ) μ ∧ exactCut (restart μ) μ 1 ∧ forgets (restart μ) 1 := by
  have h : Stationary (restart μ) μ := by
    refine ⟨hp,hn,?_,?_,?_,?_,?_⟩
    · simp [restart,avg,hn]
    · intro f g h _
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i).le
    · intro f g _
      simp [restart,avg,mul_add,sum_add_distrib]
    · intro a f _
      simp only [restart,avg,mul_sum]
      exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
    · intro f
      simp only [avg,restart,← sum_mul,hn,one_mul]
  have e (g : X → ℝ) (hg : Binary g) : 1 * spread μ g = energy (restart μ) μ g g := by
    have a (x : X) : g x * (g x - avg μ g) = g x * (1 - avg μ g) := by
      rcases hg x with hx|hx <;> simp [hx]
    rw [one_mul,spread,energy]
    simp only [restart,a,← mul_assoc,← sum_mul]
    rfl
  refine ⟨h,⟨fun g hg => (e g hg).le,?_⟩,fun _ _ _ => rfl⟩
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  have hg : Binary (spot x) := by intro z; unfold spot; split <;> simp
  refine ⟨spot x,hg,?_,e _ hg⟩
  rw [spread,show avg μ (spot x) = μ x by simp [avg,spot]]
  apply mul_pos (hp x)
  apply sub_pos.mpr
  calc
    μ x < μ x + μ y := lt_add_of_pos_right _ (hp y)
    _ = ∑ z ∈ ({x,y} : Finset X), μ z := by simp [hxy]
    _ ≤ ∑ z, μ z := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => (hp z).le)
    _ = 1 := hn

/-- Realize the prescribed singleton spectrum in dimension d. `thm:realize` -/
theorem realize {d : ℕ} {k a : ℝ} (hd : 0 < d) (hk : 0 < k)
    (ha : k ≤ a) (hu : a = k ∨ a < d * k) :
    ∃ (P : Kernel (Sites d 1)) (μ : Sites d 1 → ℝ),
      Stationary P μ ∧ exactCut P μ (k / a) ∧
        ∀ x y, mode P μ a x y ↔ x = a ∧ y = 0 := by
  let : Nontrivial (Sites d 1) :=
    ⟨⟨.inl ⟨0,hd⟩, .inr 0, by simp⟩⟩
  rcases ha.eq_or_lt with he|he
  · obtain ⟨hp,hk₁,hf⟩ := restartUnit (μ := uniform (d := d) (l := 1))
      (by intro i; unfold uniform; positivity) (uniformMass hd 1)
    rw [← he,div_self hk.ne']
    exact ⟨_,_,hp,hk₁,spectralPoint hp hf k⟩
  · obtain ⟨r,_,_,hp,hf,hg⟩ := prescribed hk he (hu.resolve_left he.ne')
    exact ⟨age r,weights r,hp,hg,spectralPoint hp hf a⟩

end FiniteSpectrum
