module

public import StarClock.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarClock

variable {V : Type} [Fintype V]

variable [DecidableEq V] {k l : ℕ} {D β : ℝ} {f g : Finset V → ℝ}

omit [Fintype V] in
private lemma connectedSlice (m : ℕ)
    (hs : ∀ (S : Finset V) (x y : V), S.card = m → x ∉ S → y ∉ S →
      f (insert x S) = f (insert y S)) (A B : Finset V)
    (ha : A.card = m+1) (hb : B.card = m+1) : f A = f B := by
  by_cases eq : A = B
  · rw [eq]
  obtain ⟨x,hx,hx'⟩ := not_subset.mp (show ¬ A ⊆ B from
    fun h => eq (eq_of_subset_of_card_le h (by omega)))
  obtain ⟨y,hy,hy'⟩ := not_subset.mp (show ¬ B ⊆ A from
    fun h => (Ne.symm eq) (eq_of_subset_of_card_le h (by omega)))
  have hys : y ∉ A.erase x := fun h => hy' (mem_of_mem_erase h)
  have hc : (A.erase x).card = m := by rw [card_erase_of_mem hx]; omega
  have h₁ := hs (A.erase x) x y hc (notMem_erase x A) hys
  rw [insert_erase hx] at h₁
  exact h₁.trans (connectedSlice m hs (insert y (A.erase x)) B
    (by rw [card_insert_of_notMem hys,hc]) hb)
termination_by (A \ B).card
decreasing_by
  have e : A.erase x \ B = (A \ B).erase x := by ext; simp; tauto
  rw [insert_sdiff_of_mem _ hy, e]
  exact card_erase_lt_of_mem (mem_sdiff.mpr ⟨hx,hx'⟩)

omit [Fintype V] [DecidableEq V] in
private lemma capped (s : Finset V) (a : V → ℝ) (b : ℝ) (h : ∀ i ∈ s, |a i| ≤ b) :
    |∑ i ∈ s, a i| ≤ (s.card:ℝ)*b := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  simp

private lemma lowerDiff (hn : Fintype.card V = k+l) (hd : Lower k l D β f g)
    (x y : V) (he : x ≠ y) (M : ℝ)
    (hM : ∀ T : Finset V, T.card = k → x ∉ T → y ∉ T →
      |f (insert x T)-f (insert y T)| ≤ M)
    (S : Finset V) (hs : S.card+1 = k) (hx : x ∉ S) (hy : y ∉ S) :
    |(D*β-(D-l))*(g (insert x S)-g (insert y S))| ≤ ((l:ℝ)-1)*M := by
  let C := (insert x (insert y S))ᶜ
  have nx : x ∉ insert y S := by simp [he,hx]
  have ny : y ∉ insert x S := by simp [Ne.symm he,hy]
  have xc : x ∉ C := by simp [C]
  have yc : y ∉ C := by simp [C]
  have ex : (insert x S)ᶜ = insert y C := by
    ext z
    simp [C]
    by_cases e : z = y
    · subst z; simp [Ne.symm he,hy]
    · simp [e]
  have ey : (insert y S)ᶜ = insert x C := by
    ext z
    simp [C]
    by_cases e : z = x
    · subst z; simp [he,hx]
    · simp [e]
  have hcc : (C.card:ℝ) = l-1 := by
    have h : C.card + 1 = l := by
      unfold C
      have ht := card_le_univ (insert x (insert y S))
      rw [card_insert_of_notMem nx, card_insert_of_notMem hy] at ht
      rw [card_compl, card_insert_of_notMem nx, card_insert_of_notMem hy]
      omega
    exact eq_sub_of_add_eq (by exact_mod_cast h)
  rw [mul_sub, hd _ (by rw [card_insert_of_notMem hx,hs]),
    hd _ (by rw [card_insert_of_notMem hy,hs]), ex, ey,
    sum_insert yc, sum_insert xc, insert_comm y x S, add_sub_add_left_eq_sub,
    ← sum_sub_distrib, ← hcc]
  apply capped
  intro i hi
  have h := mem_compl.mp hi
  simp only [mem_insert, not_or] at h
  rw [insert_comm i x, insert_comm i y]
  exact hM (insert i S) (by rw [card_insert_of_notMem h.2.2,hs])
    (by simp [Ne.symm h.1,hx]) (by simp [Ne.symm h.2.1,hy])

/-- A root comparison forces constancy across the upper layer. See `lem:flat`. -/
theorem flat {V : Type} [Fintype V] [DecidableEq V] (k l : ℕ) (D β : ℝ)
    (f g : Finset V → ℝ) (hn : Fintype.card V = k+l)
    (hu : Upper k β f g) (hd : Lower k l D β f g)
    (h : (k:ℝ)*(l-1) < (k+1:ℝ)*β*(D*β-(D-l))) :
    ∀ A B : Finset V, A.card = k+1 → B.card = k+1 → f A = f B := by
  apply connectedSlice k
  intro S x y hs hx hy
  by_cases he : x = y
  · rw [he]
  let C := univ.filter (fun T : Finset V => T.card = k ∧ x ∉ T ∧ y ∉ T)
  let d := fun T : Finset V => |f (insert x T)-f (insert y T)|
  have hS : S ∈ C := mem_filter.mpr ⟨mem_univ _,hs,hx,hy⟩
  obtain ⟨T,hT,hmax⟩ := exists_max_image C d ⟨S,hS⟩
  obtain ⟨hc,xt,yt⟩ := (mem_filter.mp hT).2
  have hb := lowerDiff hn hd x y he (d T) (fun R hr xr yr =>
    hmax R (mem_filter.mpr ⟨mem_univ _,hr,xr,yr⟩))
  have hu' : (k+1:ℝ)*β*(f (insert x T)-f (insert y T)) =
      ∑ i ∈ T, (g (insert x (T.erase i))-g (insert y (T.erase i))) := by
    rw [mul_sub, hu _ (by rw [card_insert_of_notMem xt,hc]),
      hu _ (by rw [card_insert_of_notMem yt,hc]), sum_insert xt, sum_insert yt,
      erase_insert xt, erase_insert yt, add_sub_add_left_eq_sub, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [erase_insert_of_ne (show x ≠ i by rintro rfl; contradiction),
      erase_insert_of_ne (show y ≠ i by rintro rfl; contradiction)]
  have hn' : (k+1:ℝ)*β*(D*β-(D-l)) * d T ≤ (k:ℝ)*(l-1)*d T := by
    calc
      _ ≤ |(D*β-(D-l))*((k+1:ℝ)*β*(f (insert x T)-f (insert y T)))| := by
        rw [show (D*β-(D-l))*((k+1:ℝ)*β*(f (insert x T)-f (insert y T))) =
          (k+1:ℝ)*β*(D*β-(D-l))*(f (insert x T)-f (insert y T)) by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
      _ ≤ (T.card:ℝ)*(((l:ℝ)-1)*d T) := by
        rw [hu', mul_sum]
        apply capped
        intro i hi
        exact hb (T.erase i) (by have := card_pos.mpr ⟨i,hi⟩; rw [card_erase_of_mem hi]; omega)
          (fun a => xt (mem_of_mem_erase a)) (fun a => yt (mem_of_mem_erase a))
      _ = _ := by rw [hc,mul_assoc]
  have h0 : d T ≤ 0 := by
    by_contra! hp
    exact (not_lt.mpr hn') (mul_lt_mul_of_pos_right h hp)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((hmax S hS).trans h0))

/-- The principal root is the only mode above the exchange threshold. See `lem:exclude`. -/
theorem exclude {V : Type} [Fintype V] [DecidableEq V] (k l : ℕ) (D β : ℝ)
    (hn : Fintype.card V = k+l) (hl : 0 < l) (hD : (l:ℝ) < D)
    (hp : 0 < β) (ht : 0 < D*β-(D-l))
    (h : (k:ℝ)*(l-1) < (k+1:ℝ)*β*(D*β-(D-l)))
    (hm : Mode V k l D β) : β = 1 := by
  obtain ⟨f,g,hu,hd,hv⟩ := hm
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (show k+1 ≤ (univ : Finset V).card by
    rw [card_univ,hn]; omega)
  have eq := flat k l D β f g hn hu hd h
  have hg (B : Finset V) (hb : B.card = k) :
      (D*β-(D-l))*g B = (l:ℝ)*f A := by
    rw [hd _ hb]
    have hc : Bᶜ.card = l := by rw [card_compl,hn,hb]; omega
    calc
      _ = ∑ _i ∈ Bᶜ, f A := by
        apply sum_congr rfl
        intro i hi
        exact eq _ _ (by rw [card_insert_of_notMem (mem_compl.mp hi),hb]) ha
      _ = _ := by simp [hc]
  have hf : f A ≠ 0 := by
    intro hz
    rcases hv with ⟨C,hc,hv⟩ | ⟨C,hc,hv⟩
    · exact hv ((eq _ _ hc ha).trans hz)
    · have h₁ := hg C hc
      rw [hz,mul_zero] at h₁
      exact (mul_ne_zero ht.ne' hv) h₁
  have hea : (D*β-(D-l))*((k+1:ℝ)*β*f A) = (k+1:ℝ)*((l:ℝ)*f A) := by
    rw [hu _ ha,mul_sum]
    calc
      _ = ∑ _i ∈ A, (l:ℝ)*f A := by
        apply sum_congr rfl
        intro i hi
        exact hg (A.erase i) (by rw [card_erase_of_mem hi,ha]; omega)
      _ = _ := by simp [ha]
  have hd' : 0 < D := by linarith [show (0:ℝ) < l by exact_mod_cast hl]
  have h₁ : ((β-1)*(D*β+l))*((k+1:ℝ)*f A) = 0 := by
    linarith only [hea]
  have h₂ : (β-1)*(D*β+l) = 0 :=
    (mul_eq_zero.mp h₁).resolve_right (mul_ne_zero (by positivity) hf)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right (by positivity))

end StarClock
