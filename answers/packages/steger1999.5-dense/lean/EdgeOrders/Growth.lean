module

public import EdgeOrders.Contact
public import EdgeOrders.Deficit

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

variable {V : Type} [LinearOrder V] {G S : Finset (V × V)} {d : ℕ}

private def hit (e : V × V) (v : V) : ℝ := if e.1 = v ∨ e.2 = v then 1 else 0

private theorem degree_add {e : V × V} (he : e ∉ S) (v : V) :
    (degree (insert e S) v : ℝ) = degree S v + hit e v := by
  have hh := degree_erase (S := insert e S) (mem_insert_self e S) v
  rw [erase_insert he] at hh
  rw [← hh]
  simp [hit]

private theorem hits (hr : regular G d) (hs : S ⊆ G) (v : V) :
    (∑ e ∈ G \ S, hit e v) = (d:ℝ) - degree S v := by
  rw [eq_sub_iff_add_eq,← hr v]
  have hv (T : Finset (V × V)) : (degree T v : ℝ) = ∑ e ∈ T, hit e v := by
    simp [degree,incident,hit]
  rw [hv,hv,sum_sdiff hs]

variable [Fintype V]

private def ends (S : Finset (V × V)) (e : V × V) : ℝ :=
  degree S e.1 + (degree S e.2 : ℝ)

private theorem loop_add (hg : simple G) {e : V × V} (he : e ∈ G \ S) :
    loopCount (insert e S) - loopCount S = ends S e := by
  have hj := (hg e (mem_sdiff.mp he).1).ne
  unfold loopCount
  rw [← sum_sub_distrib]
  calc
    _ = ∑ v, ((if e.1 = v then (degree S v : ℝ) else 0) +
        if e.2 = v then (degree S v : ℝ) else 0) := by
      refine sum_congr rfl (fun v _ => ?_)
      rw [degree_add (mem_sdiff.mp he).2]
      by_cases h : e.1 = v
      · subst v
        simp [hit,hj.symm]
        ring
      by_cases k : e.2 = v <;> simp [hit,h,k]
      ring
    _ = _ := by simp [sum_add_distrib,ends]

/-- The loop increment counts points at the endpoints of the new edge. -/
theorem loop_insert (hg : simple G) {e : V × V} (he : e ∈ G \ S) :
    loopCount (insert e S) - loopCount S = degree S e.1 + (degree S e.2 : ℝ) :=
  loop_add hg he

private theorem ends_sum (hg : simple G) (hr : regular G d) (hs : S ⊆ G) :
    (∑ e ∈ G \ S, ends S e) = 2*S.card*((d:ℝ)-1) - 2*loopCount S := by
  have he := endpoint_sum (hg.sub (sdiff_subset : G \ S ⊆ G)) (fun v => (degree S v : ℝ))
  rw [← degree_sum_real (hg.sub hs), sum_mul, loopCount, mul_sum, ← sum_sub_distrib]
  refine he.trans (sum_congr rfl (fun v _ => ?_))
  have hc : (degree (G \ S) v : ℝ) = d - degree S v := by
    rw [← hits hr hs]
    simp [degree,incident,hit]
  rw [hc]
  ring

/-- A new residual edge contributes a loop for each prior incidence at either endpoint. -/
theorem loopStep (G S : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d)
    (hs : S ⊆ G) :
    (∑ e ∈ G \ S, (loopCount (insert e S) - loopCount S)) =
      2*S.card*((d:ℝ)-1) - 2*loopCount S := by
  exact (sum_congr rfl (fun _ he => loop_add hg he)).trans (ends_sum hg hr hs)

private def gain (S : Finset (V × V)) (e f : V × V) : ℝ :=
  hit e f.1 * degree S f.2 + hit e f.2 * degree S f.1

omit [Fintype V] in
private theorem gain_eq (hg : simple G) {e f : V × V} (he : e ∈ G \ S)
    (hf : f ∈ (G \ S).erase e) :
    ways (insert e S) f - ways S f = gain S e f := by
  have hz : hit e f.1 * hit e f.2 = 0 := by
    unfold hit
    split
    · next h =>
      split
      · next k =>
        have hh : e ∈ (incident G f.1).erase f := mem_erase.mpr ⟨(mem_erase.mp hf).1.symm,
          mem_filter.mpr ⟨(mem_sdiff.mp he).1,h⟩⟩
        have hk : e ∈ (incident G f.2).erase f := mem_erase.mpr ⟨(mem_erase.mp hf).1.symm,
          mem_filter.mpr ⟨(mem_sdiff.mp he).1,k⟩⟩
        exact (triple_distinct hg (mem_sdiff.mp (mem_erase.mp hf).2).1 hh hk rfl).elim
      · ring
    · ring
  unfold ways gain
  rw [degree_add (mem_sdiff.mp he).2, degree_add (mem_sdiff.mp he).2]
  linear_combination hz

private theorem blocked_add (hg : simple G) {e : V × V} (he : e ∈ G \ S) :
    blocked G (insert e S) - blocked G S =
      (∑ f ∈ G \ S, gain S e f) - ways S e := by
  have hdiff : G \ insert e S = (G \ S).erase e := by ext; simp; tauto
  have hdiag : gain S e e = ends S e := by simp [gain,hit,ends,add_comm]
  have hsum := sum_congr (s₁ := (G \ S).erase e) rfl (fun _ hf => gain_eq hg he hf)
  rw [sum_sub_distrib] at hsum
  have hg' := sum_erase_add (G \ S) (gain S e) he
  have hw := sum_erase_add (G \ S) (ways S) he
  rw [hdiag] at hg'
  change (loopCount (insert e S) + _) - (loopCount S + _) = _
  rw [hdiff]
  linear_combination loop_add hg he + hsum + hg' + hw

omit [Fintype V] in
private theorem gains (hr : regular G d) (hs : S ⊆ G) (f : V × V) :
    (∑ e ∈ G \ S, gain S e f) = d * ends S f - 2 * ways S f := by
  unfold gain ways ends
  rw [sum_add_distrib,← sum_mul,← sum_mul,hits hr hs,hits hr hs]
  ring

/-- The degree increments over all insertions propagate the non-loop term at rate three. -/
theorem deficitStep (G S : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d)
    (hs : S ⊆ G) :
    (∑ e ∈ G \ S, (blocked G (insert e S) - blocked G S)) =
      d*(2*S.card*((d:ℝ)-1) - 2*loopCount S) - 3*(blocked G S - loopCount S) := by
  rw [← ends_sum hg hr hs, sum_congr rfl (fun _ he => blocked_add hg he),
    sum_sub_distrib, sum_comm]
  rw [sum_congr rfl (fun f _ => gains hr hs f),sum_sub_distrib,← mul_sum,← mul_sum]
  unfold blocked loopCount
  ring


/-- Restoring an edge whose endpoints had no available pair preserves every prior deficit. -/
theorem blocked_mono_insert (hg : simple G) {e : V × V} (he : e ∈ G \ S)
    (hz : ways S e = 0) : blocked G S ≤ blocked G (insert e S) := by
  rw [← sub_nonneg,blocked_add hg he,hz,sub_zero]
  refine sum_nonneg (fun f _ => ?_)
  unfold gain hit
  split_ifs <;> positivity


end EdgeOrders
