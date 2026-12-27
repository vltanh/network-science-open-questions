module

public import DimerLimit.Orbits

@[expose] public section

open Finset

namespace DimerLimit

variable {V : Type*} {G M N : Edges V} {S : Finset V} {b : Finset V → ℝ}
    {u v z : V} {e : Finset V}
variable {I : Type*} {c : Finset V → I} {x : Finset V → ℝ}
variable [Fintype I] {y : I → ℝ}

def Supported (G : Edges V) (c : Finset V → I) (y : I → ℝ) :=
  ∀ p : Price I, ∃ M ∈ ensemble G, dot p y ≤ ∑ e ∈ M, price p (c e)

theorem support_cap (G : Edges V) (c : Finset V → I) :
    ∃ R : Price I → ℝ, ∀ y, Supported G c y ↔ Fits R y := by
  classical
  have emp : Matching (∅ : Edges V) := by simp [Matching]
  have ok : (ensemble G).Nonempty := ⟨∅,by simp [emp]⟩
  let r (p : Price I) (M : Edges V) := ∑ e ∈ M, price p (c e)
  let m (p : Price I) := (exists_max_image (ensemble G) (r p) ok).choose
  refine ⟨fun p => r p (m p),?_⟩
  intro y
  constructor
  · intro h p
    obtain ⟨M,hm,u⟩ := h p
    exact u.trans ((exists_max_image (ensemble G) (r p) ok).choose_spec.2 M hm)
  · intro h p
    exact ⟨m p,(exists_max_image (ensemble G) (r p) ok).choose_spec.1,h p⟩

variable [DecidableEq I]

theorem amount_iff : majorized G c x ↔ Supported G c (amount G c x) := by
  simp only [majorized,Supported,amount_score]

def pinPrice (i : I) (k : Fin 4) : Price I := fun j => if i = j then k else 1

theorem pin_eval (i : I) (k : Fin 4) (y : I → ℝ) :
    dot (pinPrice i k) y = ((↑k.val : ℝ) - 1) * y i := by
  rw [dot,sum_eq_single i]
  · simp [pinPrice,price]
  · intro j _ ne
    simp [pinPrice,price,Ne.symm ne]
  · simp

theorem Supported.positive (s : Supported G c y) (i : I) : 0 ≤ y i := by
  obtain ⟨M,_,r⟩ := s (pinPrice i 0)
  have h : (∑ e ∈ M, price (pinPrice i 0) (c e)) ≤ 0 := by
    apply sum_nonpos
    intro e _
    by_cases p : i = c e <;> simp [price,pinPrice,p]
  rw [pin_eval] at r
  simpa using r.trans h

theorem Supported.empty (s : Supported G c y) (i : I) (e : fiber G c i = ∅) : y i = 0 := by
  obtain ⟨M,hm,r⟩ := s (pinPrice i 2)
  have h : (∑ f ∈ M, price (pinPrice i 2) (c f)) = 0 := by
    apply sum_eq_zero
    intro f h
    have p : i ≠ c f := by
      intro a
      have n : f ∈ fiber G c i := mem_filter.mpr ⟨(mem_ensemble.mp hm).1 h,a.symm⟩
      rw [e] at n
      exact notMem_empty _ n
    simp [price,pinPrice,p]
  rw [pin_eval,h] at r
  norm_num at r
  exact r.antisymm (s.positive i)

theorem Supported.rep (s : Supported G c y) : amount G c (spread G c y) = y := by
  funext i
  by_cases e : fiber G c i = ∅
  · simp [amount,e,s.empty _ e]
  · let S := fiber G c i
    have p : (#S : ℝ) ≠ 0 := by exact_mod_cast (card_ne_zero.mpr (ne_empty_iff_nonempty.mp e))
    change ∑ f ∈ S, spread G c y f = y i
    trans ∑ _ ∈ S, y i / #S
    · refine sum_congr rfl ?_
      intro f hf
      have h : c f = i := (mem_filter.mp hf).2
      simp [spread,h,S]
    · rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ p]

theorem Supported.lift (s : Supported G c y) :
    majorized G c (spread G c y) ∧ ∀ e, 0 ≤ spread G c y e := by
  rw [amount_iff,s.rep]
  exact ⟨s,fun e => div_nonneg (s.positive _) (Nat.cast_nonneg _)⟩

omit [Fintype I] in
theorem fiber_distance {w : Finset V → ℝ} (a : ConstantOn G c x) (d : ConstantOn G c w)
    (i : I) :
    ∑ e ∈ fiber G c i, |w e - x e| = |amount G c w i - amount G c x i| := by
  let F := fiber G c i
  by_cases empty : F = ∅
  · simp [amount,show fiber G c i = ∅ from empty]
  obtain ⟨e,he⟩ := ne_empty_iff_nonempty.mp empty
  have shift (f : Finset V → ℝ) (t : ConstantOn G c f) (d) (h : d ∈ F) :
      f d = f e := by
    obtain ⟨hd,r⟩ := mem_filter.mp h
    obtain ⟨a,s⟩ := mem_filter.mp he
    exact t _ hd _ a (r.trans s.symm)
  have eq (f : Finset V → ℝ) (t : ConstantOn G c f) :
      amount G c f i = (#F : ℝ) * f e := by
    rw [amount,← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl (shift f t)
  rw [eq w d,eq x a,← mul_sub,abs_mul,Nat.abs_cast,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl ?_
  intro u h
  rw [shift w d u h,shift x a u h]

theorem amount_l1 {w : Finset V → ℝ} (a : ConstantOn G c x) (d : ConstantOn G c w) :
    ∑ e ∈ G, |w e - x e| = ∑ i, |amount G c w i - amount G c x i| := by
  rw [← sum_fiberwise G c]
  exact sum_congr rfl fun i _ => fiber_distance a d i

variable [Fintype V] [DecidableEq V]

def Edmonds (G : Edges V) (x : Finset V → ℝ) : Prop :=
  (∀ e ∈ G, 0 ≤ x e) ∧ (∀ v, (∑ e ∈ incident G v, x e) ≤ 1) ∧
    ∀ S : Finset V, #S % 2 = 1 → (2 : ℕ) * (∑ e ∈ inside G S, x e) ≤ (#S : ℝ) - 1

theorem Supported.rows (g : Pairs G) (o : OrbitClasses G c) (s : Supported G c y) :
    Edmonds G (spread G c y) := by
  obtain ⟨m,p⟩ := s.lift
  exact ⟨fun e _ => p e,matching_rows g (fun e _ => p e)
    (m.test o (spread_constant G c y))⟩

/-- An invariant edge profile can be moved to any feasible size,
with a displacement bound depending only on the class index type. -/
theorem move_profile (I : Type*) [Fintype I] [DecidableEq I] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (V : Type*) [Fintype V] [DecidableEq V]
      (G : Edges V) (c : Finset V → I), Pairs G → OrbitClasses G c →
      ∀ x z : Finset V → ℝ, ConstantOn G c x → majorized G c x → majorized G c z →
      ∃ w, ConstantOn G c w ∧ Edmonds G w ∧ majorized G c w ∧
        (∑ e ∈ G, w e) = (∑ e ∈ G, z e) ∧
        (∑ e ∈ G, |w e - x e|) ≤ K * |(∑ e ∈ G, x e) - ∑ e ∈ G, z e| := by
  obtain ⟨K,p,h⟩ := slice_estimate I
  refine ⟨K,p,?_⟩
  intro V _ _ G c g o x z a mx mz
  obtain ⟨R,r⟩ := support_cap G c
  obtain ⟨y,hy,s,l⟩ := h R _ _ ((r _).mp (amount_iff.mp mx)) ((r _).mp (amount_iff.mp mz))
  have t := (r _).mpr hy
  have d := spread_constant G c y
  refine ⟨_,d,t.rows g o,t.lift.1,?_,?_⟩
  · rw [← amount_sum G c,t.rep,s,amount_sum]
  · rw [amount_l1 a d,t.rep]
    simpa only [amount_sum] using l

end DimerLimit
