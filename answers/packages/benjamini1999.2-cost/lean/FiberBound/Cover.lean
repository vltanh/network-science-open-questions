module

public import FiberBound.Frames
public import FiberBound.Periods

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

variable {H : Type} [Group H] {n : ℕ}

/-- The attachment or backward edge used by a vertex, if any. -/
def arrow (p : H) (s : State H n) (a : H) : Option H :=
  if active p s.1 then
    if 0 < s.2.2.val ∧ a ≠ back p s then some (back p s) else none
  else some (if a = port s 1 then port s p else port s 1)

lemma sends {p : H} (hp : p ≠ 1) {s : State H n} {a i : H} (h : arrow p s a = some i) :
    a ≠ i ∧ active p (cross i s).1 ∧ (active p s.1 → down s i) := by
  unfold arrow at h
  split at h
  next ha =>
    split at h
    next hr =>
      obtain rfl := Option.some.inj h
      exact ⟨hr.2, back_active ha, fun _ => back_down hp _⟩
    next => contradiction
  next ha =>
    split at h
    next he =>
      obtain rfl := Option.some.inj h
      exact ⟨he ▸ port_ne hp.symm, by simp [active], fun h => (ha h).elim⟩
    next he =>
      obtain rfl := Option.some.inj h
      exact ⟨he, by simp [active], fun h => (ha h).elim⟩

lemma no_reverse {p : H} (hp : p ≠ 1) {s : State H n} {a i : H}
    (h : arrow p s a = some i) (b : H) : arrow p (cross i s) b ≠ some i := by
  intro hr
  obtain ⟨_,ha,hd⟩ := sends hp h
  obtain ⟨_,ha',hd'⟩ := sends hp hr
  rw [cross_twice] at ha'
  exact (reverse_down s i).mp (hd' ha) (hd ha')

lemma sends_anchor {p : H} (hp : p ≠ 1) {s : State H n} {x : Base H} {a i : H}
    (h : arrow p (state s x) a = some i) (b : H) :
    anchor p s (x,a) = anchor p s (step i*x,b) := by
  have ha : active p (state s (step i*x)).1 := by
    rw [state_step]
    exact (sends hp h).2.1
  simp only [anchor,home, ha, ite_true]
  unfold arrow at h
  split at h
  next hc =>
    rw [ite_eq_left hc]
    split at h
    next hr =>
      obtain rfl := Option.some.inj h
      exact stem_back hp s x hr.1
    next => contradiction
  next hc =>
    rw [ite_eq_right hc,Option.some.inj h]

variable [Fintype H]

def out (p : H) (s : State H n) (i : H) := univ.filter (fun a => arrow p s a = some i)

def incidence (p : H) (s : State H n) (a i : H) : ℝ :=
  if a ≠ i then width (region p s (1,a)) (step i) i else 0

lemma charge_both {p : H} (hp : p ≠ 1) (s : State H n) (a i : H)
    (k : ℕ) (hH : Fintype.card H = k+1) :
    (if arrow p s a = some i then (k:ℝ) else 0) +
    (if a ≠ i then ((out p (cross i s) i).card:ℝ) else 0) ≤ incidence p s a i := by
  by_cases ha : arrow p s a = some i
  · have hne := (sends hp ha).1
    have he : out p (cross i s) i = ∅ :=
      eq_empty_of_forall_notMem fun b hb => no_reverse hp ha b (mem_filter.mp hb).2
    have hw : slice (region p s (1,a)) (step i) = univ := by
      ext b
      have hs : arrow p (state s 1) a = some i := by simp [ha]
      simpa using (sends_anchor hp hs b).symm
    simp [incidence,ha,hne,he,width,hw,card_erase_of_mem (mem_univ i),hH]
  · have hw : out p (cross i s) i ⊆ (slice (region p s (1,a)) (step i)).erase i := by
      intro b hb
      have hr := (mem_filter.mp hb).2
      have hs : arrow p (state s (step i)) b = some i := by
        simpa [state_step] using (show arrow p (state s (step i*1)) b = some i from
          (by rw [state_step,state_root]; exact hr))
      have hq := sends_anchor hp hs a
      refine mem_erase.mpr ⟨(sends hp hr).1, mem_slice.mpr ?_⟩
      simpa using hq
    by_cases hne : a ≠ i
    · rw [incidence,ite_eq_right ha,ite_eq_left hne,ite_eq_left hne,zero_add,width]
      exact_mod_cast card_le_card hw
    · simp [incidence,ha,hne]

lemma count_ports {p : H} (hp : p ≠ 1) (s : State H n) (i : H)
    (k : ℕ) (hH : Fintype.card H = k+1) :
    k * ((out p s i).card + ((out p (cross i s) i).card:ℝ)) ≤
      ∑ a, incidence p s a i := by
  have h := sum_le_sum (s := univ) fun a _ => charge_both hp s a i k hH
  apply LE.le.trans _ h
  have hj : univ.filter (fun a : H => a ≠ i) = univ.erase i := by
    ext; simp
  rw [sum_add_distrib,← sum_filter,← sum_filter,hj, sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,hH]
  simp only [Nat.add_sub_cancel,out,mul_add,mul_comm]
  exact le_rfl

lemma count_oriented {p : H} (hp : p ≠ 1) (n k : ℕ) (hH : Fintype.card H = k+1) :
    (2:ℝ)*k*(∑ s : State H n, ∑ i, ((out p s i).card : ℝ)) ≤
      ∑ s : State H n, ∑ a : H, inside (region p s (1,a)) (1,a) := by
  have hi (s : State H n) :
      ∑ a : H, inside (region p s (1,a)) (1,a) = ∑ i, ∑ a, incidence p s a i := by
    simp_rw [inside_formula,mul_one]
    rw [sum_comm]; rfl
  simp_rw [hi]
  rw [sum_comm (s := (univ : Finset (State H n))),
    sum_comm (s := (univ : Finset (State H n))), mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := sum_le_sum (s := (univ : Finset (State H n))) fun s _ => count_ports hp s i k hH
  refine LE.le.trans ?_ h
  rw [← mul_sum,sum_add_distrib]
  have he : ∑ s : State H n, ((out p (cross i s) i).card : ℝ) =
      ∑ s : State H n, ((out p s i).card : ℝ) :=
    Equiv.sum_comp (crossPerm n i) (fun s => ((out p s i).card : ℝ))
  rw [he]
  exact le_of_eq (by ring)

lemma out_sum (p : H) (s : State H n) (k : ℕ) (hH : Fintype.card H = k+1) :
    ∑ i, ((out p s i).card : ℝ) = if active p s.1 then
      (if 0 < s.2.2.val then (k:ℝ) else 0) else k+1 := by
  have hs : ∑ i, ((out p s i).card : ℝ) =
      ∑ a, if arrow p s a ≠ none then (1:ℝ) else 0 := by
    simp only [out, ← sum_boole]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    cases h : arrow p s a <;> simp
  rw [hs]
  by_cases ha : active p s.1
  · by_cases hr : 0 < s.2.2.val
    · have hj : univ.filter (fun a => a ≠ back p s) = univ.erase (back p s) := by
        ext a; simp
      simp [arrow,ha,hr]
      rw [sum_ite,sum_const_zero,zero_add,sum_const,nsmul_eq_mul,hj,
        card_erase_of_mem (mem_univ _),card_univ,hH]
      simp
    · simp [arrow,ha,hr]
  · simp [arrow,ha,hH]

lemma total_sent {p : H} (hp : p ≠ 1) (n k : ℕ) (hn : 0 < n)
    (hH : Fintype.card H = k+1) :
    (∑ s : State H n, ∑ i, ((out p s i).card:ℝ)) =
      2 * (2 * ((n:ℝ)-1)*k + (k-1:ℝ)*n*(k+1)) := by
  let : NeZero n := ⟨hn.ne'⟩
  have hactive : univ.filter (active p) = {1,p} := by ext a; simp [active]
  have hcard : (univ.filter (active p)).card = 2 := by
    rw [hactive,card_pair hp.symm]
  have hrest : (univ.filter fun y => ¬active p y).card + 1 = k := by
    have h := card_filter_add_card_filter_not (s := univ) (active p)
    rw [card_univ,hH,hcard] at h
    omega
  have hs : ((univ.filter fun y => ¬active p y).card : ℝ) = k-1 := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast hrest
  have hpos : univ.filter (fun r : Fin n => 0 < r.val) = univ.erase 0 := by
    ext a
    simp [Nat.pos_iff_ne_zero]
  have hcut : (∑ r : Fin n, if 0 < r.val then (k:ℝ) else 0) = ((n:ℝ)-1)*k := by
    rw [← sum_filter,hpos,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin,Nat.cast_sub hn, Nat.cast_one]
  have hrow (y : H) :
      (∑ t : Bool × Fin n, ∑ i, ((out p (y,t) i).card:ℝ)) =
        if active p y then 2*((n:ℝ)-1)*k else 2*n*(k+1) := by
    rw [Fintype.sum_prod_type]
    by_cases ha : active p y
    · simp only [out_sum _ _ k hH,ha,ite_true,hcut]
      simp
      ring
    · simp [out_sum _ _ k hH,ha]
      ring
  rw [Fintype.sum_prod_type]
  simp_rw [hrow]
  rw [sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hcard,hs]
  push_cast
  ring

/-- Proposition 17 `prop:periodicConstruction`.
Involutions on a finite state space orient and cut the active lines periodically. -/
theorem periodicConstruction {H : Type} [Group H] [Fintype H] {G : Type} [Group G]
    (e : G ≃ Vertex H) (S : Finset G) (he : presentation e S)
    (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1)
    (n : ℕ) (hn : 0 < n) :
    ∃ d ∈ periodicMeans e, 2 * packed k / (k+1) - 4*(k:ℝ)^2/((k+1)^2*n) ≤ d := by
  obtain ⟨p,hp⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card H by omega) (1 : H)
  let : NeZero n := ⟨hn.ne'⟩
  refine ⟨_, liftPeriodic he (region p) (region_cells p) (region_shift p n), ?_⟩
  have h := count_oriented hp n k hH
  rw [total_sent hp n k hn hH] at h
  refine LE.le.trans ?_ (div_le_div_of_nonneg_right h (by positivity))
  simp only [State, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, hH, packed]
  push_cast
  apply le_of_eq
  field_simp
  ring

end FiberBound
