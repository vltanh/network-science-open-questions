module

public import LateClique.Past

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {n L t b d i j W : ℕ} {ω : Drawing n L} {p : Slot L} {v : Fin n}


def edgeMass (d : ℕ) (ω : Drawing n L) (i : ℕ) : ℝ :=
  if validPrefix d ω i then ∏ a ∈ univ.filter (fun a : Fin L => a.val < i),
    (n:ℝ)^2 / #(options d univ (pastGraph ω a.val)) else 0

@[simp] lemma edgeMass_zero (d : ℕ) (ω : Drawing n L) : edgeMass d ω 0 = 1 := by
  simp [edgeMass]

lemma agree.edgeMass_eq {ω' : Drawing n L} (h : agree ω ω' (2*i)) (d : ℕ) :
    edgeMass d ω i = edgeMass d ω' i := by
  rw [edgeMass,edgeMass,h.valid]
  split
  · apply prod_congr rfl
    intro a ha
    have := (mem_filter.mp ha).2
    rw [(h.mono (show 2*a.val ≤ 2*i by omega)).past]
  rfl

lemma edgeMass_succ (d : ℕ) (ω : Drawing n L) (a : Fin L) :
    edgeMass d ω (a.val+1) = edgeMass d ω a.val *
      (if (ω (a,false),ω (a,true)) ∈ options d univ (pastGraph ω a.val)
        then (n:ℝ)^2 / #(options d univ (pastGraph ω a.val)) else 0) := by
  have he : (univ.filter (fun c : Fin L => c.val < a.val+1)) =
      insert a (univ.filter (fun c : Fin L => c.val < a.val)) := by
    ext c
    simp
    omega
  rw [edgeMass,edgeMass,validPrefix_succ,he,prod_insert (by simp)]
  split_ifs <;> simp_all [mul_comm]

lemma edgeMass_update (d : ℕ) (ω : Drawing n L) (a : Fin L) (x y : Fin n) :
    edgeMass d (updatePair ω a x y) (a.val+1) = edgeMass d ω a.val *
      (if (x,y) ∈ options d univ (pastGraph ω a.val)
        then (n:ℝ)^2 / #(options d univ (pastGraph ω a.val)) else 0) := by
  have h := updatePair_agree ω a x y
  rw [edgeMass_succ,h.edgeMass_eq,h.past,update_left,update_right]

lemma edgeMass_step (hn : 0 < n) (hd : 1 ≤ d) (hL : 2*L+200*d^2 ≤ d*n)
    (a : Fin L) (f : Graph (Fin n) → ℝ) :
    uniformMean (fun ω : Drawing n L => edgeMass d ω (a.val+1) * f (pastGraph ω (a.val+1))) =
    uniformMean (fun ω : Drawing n L => edgeMass d ω a.val * run d f 1 (pastGraph ω a.val)) := by
  rw [uniform_pair hn a]
  congr 1
  funext ω
  by_cases h : validPrefix d ω a.val
  · have hs : Stage d (deficit d univ (pastGraph ω a.val) / 2) (pastGraph ω a.val) := by
      obtain ⟨hv,he,-⟩ := h.structure a.isLt.le
      exact ⟨hd,by omega,hv,rfl⟩
    have hu (x y) : pastGraph (updatePair ω a x y) (a.val+1) =
        link (pastGraph ω a.val) x y := by
      rw [past_next,(updatePair_agree _ _ _ _).past,update_left,update_right]
    rw [run,ite_eq_left hs.live,sum_grid _ (fun x y => run d f 0 (link (pastGraph ω a.val) x y))]
    have hi (P : Prop) [Decidable P] (x y : ℝ) :
        (if P then x else 0) * y = x * (if P then y else 0) := by split <;> simp
    simp only [uniformMean,Fintype.card_fin,edgeMass_update,hu,mul_assoc,hi,run,
      div_eq_mul_inv,← mul_sum,← sum_mul]
    have hp : (n:ℝ) ≠ 0 := by positivity
    field_simp
  simp only [edgeMass_update,show edgeMass d ω a.val = 0 by simp [edgeMass,h],zero_mul]
  let : NeZero n := ⟨hn.ne'⟩
  simp [mean_const]

lemma prefixMean (hn : 0 < n) (hd : 1 ≤ d) (hL : 2*L+200*d^2 ≤ d*n)
    (ht : t ≤ L) (f : Graph (Fin n) → ℝ) :
    uniformMean (fun ω : Drawing n L => edgeMass d ω t * f (pastGraph ω t)) =
      run d f t emptyGraph := by
  induction t generalizing f with
  | zero =>
    let : NeZero n := ⟨hn.ne'⟩
    simp [run,mean_const]
  | succ t ih =>
    let a : Fin L := ⟨t,ht⟩
    exact (edgeMass_step hn hd hL a f).trans ((ih (by omega) _).trans
      (run_add d t 1 f emptyGraph).symm)

lemma cut_run_le (d W : ℕ) (η : ℝ) (G : Graph (Fin n)) :
    run d (indicator (emptyCut η)) W G ≤ indicator (emptyCut η) G := by
  by_cases h : emptyCut η G
  · exact (prob_bounds d _ _ G).2.trans (by rw [indicator,ite_eq_left h])
  rw [indicator,ite_eq_right h]
  induction W generalizing G with
  | zero => simp [run,indicator,h]
  | succ W ih =>
    rw [run]
    split
    · apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      apply sum_nonpos
      rintro ⟨x,y⟩ _
      apply ih
      rintro ⟨S,h₁,h₂,hs⟩
      exact h ⟨S,h₁,h₂,fun v hv w hw e => hs v hv w hw (Or.inl e)⟩
    exact ih _ h

lemma emptyCut_bound (hL : L ≤ d*n/2) (η : ℝ) :
    process (V:=Fin n) d (emptyCut η) ≤
      run d (indicator (V:=Fin n) (emptyCut η)) L emptyGraph := by
  rw [process,Fintype.card_fin,← Nat.add_sub_of_le hL,run_add]
  exact run_mono (cut_run_le _ _ _) d L emptyGraph

end LateClique
