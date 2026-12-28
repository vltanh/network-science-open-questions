module

public import DeficiencyTime.Defs

@[expose] public section
open Finset Function Filter Topology
open scoped Classical
noncomputable section

namespace DeficiencyTime


/-- The first crossing at m equals the average over marked deletions. See `thm:reversal`. -/
theorem reverseHit {Ω : Type} [Fintype Ω] (m d : ℕ) (D : Ω → ℕ → ℕ)
    (del : Ω → Fin m → ℕ) (w : Ω → ℝ) (f : Ω → Fin m → ℝ)
    (σ : Fin m → Equiv.Perm Ω) (hm : ∀ h, Monotone (D h))
    (hs : ∀ i h, D (σ i h) m = D h m ∧ D (σ i h) (m-1) = del h i ∧ w (σ i h) = f h i) :
    (m:ℝ) * ∑ h, hit d m (D h) (w h) = ∑ h, ∑ i, exposed d (D h m) (del h i) (f h i) := by
  have hpoint (i : Fin m) (h : Ω) :
      hit d m (D (σ i h)) (w (σ i h)) = exposed d (D h m) (del h i) (f h i) := by
    have hpos : 0 < m := Nat.zero_lt_of_lt i.isLt
    have he : first d m (D (σ i h)) ↔ d < D h m ∧ del h i ≤ d := by
      unfold first
      rw [← (hs i h).1, ← (hs i h).2.1]
      exact and_congr_right fun _ =>
        ⟨fun hu => hu (m-1) (by omega),
         fun hu j hj => (hm _ (show j ≤ m-1 by omega)).trans hu⟩
    simp only [hit, exposed, he, (hs i h).2.2]
  have havg (i : Fin m) :
      (∑ h, exposed d (D h m) (del h i) (f h i)) = ∑ h, hit d m (D h) (w h) := by
    simp_rw [← hpoint]
    exact Equiv.sum_comp (σ i) (fun h => hit d m (D h) (w h))
  rw [sum_comm (s := univ) (t := univ) (f := fun h i => exposed d (D h m) (del h i) (f h i))]
  simp [havg]

/-- Degree losses for ordinary edges, loops and pruned cubic loops. See `lem:loss`. -/
theorem dropLaw (l : Bool) (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    loss l a b ≤ 2 ∧
    (1 ≤ loss l a b ↔ (a ≥ 4 ∨ b ≥ 4)) ∧
    (2 ≤ loss l a b ↔ if l then a ≥ 5 else a ≥ 4 ∧ b ≥ 4) := by
  cases l <;> by_cases h : a = 3 <;> simp [loss, remaining, h] <;> omega

/-- Expectations of candidate pairs and loop witnesses. See `lem:mean`. -/
theorem meanCount {Ω A B : Type} [Fintype Ω] (p : Ω → ℝ)
    (a : Finset A) (b : Finset B) (x : Ω → A → ℝ) (y : Ω → B → ℝ)
    (u v : ℝ) (hx : ∀ i ∈ a, ∑ h, p h * x h i = u)
    (hy : ∀ i ∈ b, ∑ h, p h * y h i = v) :
    ∑ h, p h * ((∑ i ∈ a, x h i) + ∑ i ∈ b, y h i) = a.card * u + b.card * v := by
  have hs {I : Type} (s : Finset I) (g : Ω → I → ℝ) (c : ℝ)
      (hg : ∀ i ∈ s, ∑ h, p h * g h i = c) :
      ∑ h, p h * ∑ i ∈ s, g h i = s.card * c := by
    simp_rw [mul_sum]
    rw [sum_comm, sum_congr rfl hg, sum_const, nsmul_eq_mul]
  simp_rw [mul_add]
  rw [sum_add_distrib, hs a x u hx, hs b y v hy]

/-- A marked path is an ordered pair of sequences. See `lem:split`. -/
theorem splitPath (n : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ i ∈ range (n+1), markedSum F i =
      ∑ a ∈ range (n+1), ∑ b ∈ range (n+1-a), F a b := by
  unfold markedSum
  rw [sum_sigma' (σ := fun _ => ℕ), sum_sigma' (σ := fun _ => ℕ)]
  refine sum_nbij' (fun x => ⟨x.2, x.1-x.2⟩) (fun x => ⟨x.1+x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,a⟩ h
    simp only [mem_sigma, mem_range] at *
    omega
  · rintro ⟨a,b⟩ h
    simp only [mem_sigma, mem_range] at *
    omega
  · rintro ⟨i,a⟩ h
    simp only [mem_sigma, mem_range] at h
    simp [Nat.add_sub_of_le (show a ≤ i by omega)]
  · rintro ⟨a,b⟩ _
    simp
  · exact fun _ _ => rfl

/-- Marked decorations factor into a common size weight and an eligible edge count. See `thm:crossing`. -/
theorem crossingLaw {Ω K E : Type} [Fintype Ω] [Fintype K] (m d : ℕ) (D : Ω → ℕ → ℕ)
    (del : Ω → Fin m → ℕ) (w : Ω → ℝ) (f : Ω → Fin m → ℝ)
    (σ : Fin m → Equiv.Perm Ω) (hm : ∀ h, Monotone (D h))
    (hs : ∀ i h, D (σ i h) m = D h m ∧ D (σ i h) (m-1) = del h i ∧ w (σ i h) = f h i)
    (eligible : K → Finset E) (F : Ω → K → E → ℝ) (p : K → ℝ) (Z : ℝ)
    (hf : ∀ h, (∑ i, exposed d (D h m) (del h i) (f h i)) =
      ∑ k, ∑ e ∈ eligible k, F h k e)
    (hz : ∀ k, ∀ e ∈ eligible k, ∑ h, F h k e = p k * Z) :
    (m:ℝ) * ∑ h, hit d m (D h) (w h) = (∑ k, p k * (eligible k).card) * Z := by
  rw [reverseHit m d D del w f σ hm hs]
  simp_rw [hf]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm, sum_congr rfl (hz k), sum_const, nsmul_eq_mul]
  ring

end DeficiencyTime
