module

public import SparseColours.SlopeShift
public import SparseColours.SlopeEndpoint

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ.Slope

open Filter Topology
open Real (sqrt exp)

variable {n q m : ℕ} {θ : ℝ}

def leftHit (u : Side n) (a : Action n) : ℝ := flag (incident (left (halves n) u)) (edge a)
def rightHit (v : Side n) (a : Action n) : ℝ := flag (incident (right (halves n) v)) (edge a)

lemma ll (u : Side n) (a : Inside n) : leftHit u (.inl a) = hit incident u a := by
  simp [leftHit,flag,hit,incident,edge,edgeMap,left]
lemma rr (v : Side n) (b : Inside n) :
    rightHit v (.inr (.inl b)) = hit incident v b := by
  simp [rightHit,flag,hit,incident,edge,edgeMap,right]
lemma lr (u : Side n) (b : Inside n) : leftHit u (.inr (.inl b)) = 0 := by
  simp [leftHit,flag,incident,edge,edgeMap,left,right]
lemma rl (v : Side n) (a : Inside n) : rightHit v (.inl a) = 0 := by
  simp [rightHit,flag,incident,edge,edgeMap,left,right]
lemma lc (u : Side n) (e : Between n) :
    leftHit u (.inr (.inr e)) = if u = e.1 then 1 else 0 := by
  simp [leftHit,flag,incident,edge,join,left,right]
lemma rc (v : Side n) (e : Between n) :
    rightHit v (.inr (.inr e)) = if v = e.2 then 1 else 0 := by
  simp [rightHit,flag,incident,edge,join,left,right]

lemma rate_inside (hn : 2 ≤ n) (v : Side n) : avg (hit incident v) = 2/n := by
  simpa [Side] using pair_hit_vertex (by simpa [Side]) v

lemma left_cross (hn : 2 ≤ n) (u : Side n) :
    avg (fun e : Between n => leftHit u (.inr (.inr e))) = 1/n := by
  simp only [avg,Between,lc,Side,Fintype.sum_prod_type]
  rw [sum_comm]
  simp
  field_simp

lemma right_cross (hn : 2 ≤ n) (v : Side n) :
    avg (fun e : Between n => rightHit v (.inr (.inr e))) = 1/n := by
  simp only [avg,Between,rc,Side,Fintype.sum_prod_type]
  simp
  field_simp

lemma left_step (hn : 2 ≤ n) (u : Side n) : step θ (leftHit u) = 1/n := by
  rw [step,left_cross hn]
  simp only [ll,lr,rate_inside hn,avg_zero]
  ring

lemma right_step (hn : 2 ≤ n) (v : Side n) : step θ (rightHit v) = 1/n := by
  rw [step,right_cross hn]
  simp only [rl,rr,rate_inside hn,avg_zero]
  ring

lemma joint_step (u v : Side n) :
    step θ (fun a => leftHit u a * rightHit v a) = θ * (1/n)^2 := by
  simp only [step,lr,rl,lc,rc,avg,Between,Side,Fintype.sum_prod_type]
  simp [sq]


lemma step_product (hn : 2 ≤ n) (hθ : θ ≤ 1) (u v : Side n) (a b : ℝ)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    step θ (fun i => (a + r * leftHit u i) * (b + s * rightHit v i)) ≤
    (a + r * (1/n)) * (b + s * (1/n)) := by
  have h (i : Action n) : (a + r * leftHit u i) * (b + s * rightHit v i) =
      a*b + r*b * leftHit u i + a*s * rightHit v i + r*s * (leftHit u i * rightHit v i) := by
    ring
  simp only [h,step_add,step_mul,step_const hn,left_step hn,right_step hn,joint_step]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hr hs) (sq_nonneg (1/(n:ℝ))))
    (sub_nonneg.mpr hθ)]

lemma hit_update {V : Type} [Fintype V] (f : ℕ → ℝ) (g : Graph V) (u : V)
    (e : Pair V) (b : ℕ) :
    f (degree (incident u) (e ::ₘ g)+b) =
      f (degree (incident u) g+b) +
      (f (degree (incident u) g+b+1) - f (degree (incident u) g+b)) * flag (incident u) e := by
  by_cases he : incident u e = true
  · rw [(incident_step _ he _).1,Nat.add_right_comm]
    simp [flag,he]
  · rw [(absent_step _ he _).1]
    simp [flag,he]

lemma reach_next (q m n i : ℕ) :
    let f := reachDegree q (1/n) m
    reachDegree q (1/n) (m+1) i = f i + (f (i+1) - f i) * (1/n) := by
  simp only [reachDegree]
  ring

/-- Product of the probabilities of reaching degree q at two opposite
vertices, including b prescribed hits at each endpoint. -/
def joint (q m b : ℕ) (w : State n) (e : Between n) : ℝ :=
  reachDegree q (1/n) m (dLeft w e.1 + b) * reachDegree q (1/n) m (dRight w e.2 + b)

lemma joint_bound (hn : 2 ≤ n) (hθ : θ ≤ 1) (q m b : ℕ) (w : State n) (e : Between n) :
    step θ (fun i => joint q m b (put w i) e) ≤ joint q (m+1) b w e := by
  have h := trial_pos hn
  have hm := reach_mono (q:=q) h.1.le h.2 m
  have hp (i : ℕ) := sub_nonneg.mpr (hm (Nat.le_succ i))
  simp only [joint,dLeft,dRight,whole_put,hit_update,reach_next]
  exact step_product hn hθ e.1 e.2 _ _ (hp _) (hp _)



def assigned (q m : ℕ) (w : State n) : ℝ := (w.z.map (joint q m 0 w)).sum

def candidate (q m : ℕ) (w : State n) : ℝ := avg (joint q m 1 w)

lemma assigned_zero (q : ℕ) (w : State n) : assigned q 0 w = survivors q w := by
  apply congrArg Multiset.sum
  refine Multiset.map_congr rfl fun e _ => ?_
  simp only [joint,reachDegree,high,add_zero]
  by_cases hl : q ≤ dLeft w e.1 <;> simp [hl]

lemma joint_insert (q m : ℕ) (w : State n) (e : Between n) :
    joint q m 0 (put w (.inr (.inr e))) e = joint q m 1 w e := by
  have hl : incident (left (halves n) e.1) (join e) = true := (incident_iff _ _).mpr (.inl rfl)
  have hr : incident (right (halves n) e.2) (join e) = true := (incident_iff _ _).mpr (.inr rfl)
  simp only [joint,dLeft,dRight,whole_put,add_zero]
  change reachDegree q (1/n) m (degree _ (join e ::ₘ _)) *
    reachDegree q (1/n) m (degree _ (join e ::ₘ _)) = _
  rw [(incident_step _ hl _).1,(incident_step _ hr _).1]

def newMark (q m : ℕ) (w : State n) : Action n → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (joint q m 1 w))

lemma assigned_put (q m : ℕ) (w : State n) (i : Action n) :
    assigned q m (put w i) = newMark q m w i + (w.z.map (joint q m 0 (put w i))).sum := by
  rcases i with a|b|e
  · exact (zero_add _).symm
  · exact (zero_add _).symm
  · change ((e ::ₘ w.z).map (joint q m 0 (put w (.inr (.inr e))))).sum = _
    rw [Multiset.map_cons,Multiset.sum_cons,joint_insert]
    rfl

lemma assigned_step (hn : 2 ≤ n) (hθ : θ ≤ 1) (q m : ℕ) (w : State n) :
    step θ (fun i => assigned q m (put w i)) ≤
      θ * candidate q m w + assigned q (m+1) w := by
  have h : step θ (newMark q m w) = θ * candidate q m w := by simp [newMark,step,candidate]
  simp only [assigned_put,step_add,h,step_mark]
  exact add_le_add_right (Multiset.sum_map_le_sum_map _ _ fun _ _ =>
    joint_bound hn hθ q m 0 w _) _

lemma candidate_step (hn : 2 ≤ n) (hθ : θ ≤ 1) (q m : ℕ) (w : State n) :
    step θ (fun i => candidate q m (put w i)) ≤ candidate q (m+1) w := by
  rw [show (fun i => candidate q m (put w i)) =
    (fun i => avg (joint q m 1 (put w i))) by rfl,step_avg]
  exact avg_le fun _ => joint_bound hn hθ _ _ _ _ _



lemma marked_sum (hn : 2 ≤ n) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (q m : ℕ) (w : State n) :
    mix θ (survivors q) m w ≤ assigned q m w + (m:ℝ)*θ * candidate q (m-1) w := by
  induction m generalizing w with
  | zero => simp [mix,assigned_zero]
  | succ m ih =>
    have h := step_le hθ hθ' (fun i => ih (put w i))
    rw [step_add,step_mul] at h
    rw [mix,Nat.add_sub_cancel,Nat.cast_succ]
    have h' : (m:ℝ)*θ * step θ (fun i => candidate q (m-1) (put w i)) ≤
        (m:ℝ)*θ * candidate q m w := by
      cases m with
      | zero => simp
      | succ m =>
        exact mul_le_mul_of_nonneg_left (candidate_step hn hθ' q m w) (by positivity)
    refine h.trans ((add_le_add (assigned_step hn hθ' q m w) h').trans_eq ?_)
    ring

/-- Marking a draw joining opposite parts gives one free hit at each
of its endpoints. Each other draw hits both with probability at most
the product of its marginal probabilities. -/
lemma survivors_estimate (hn : 2 ≤ n) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    {M : ℕ} (hm : m ≤ M) (hM : q ≤ M) :
    mix θ (survivors q) m (start n) ≤ (m:ℝ)*θ * (endpointBound q n M)^2 := by
  have h := marked_sum hn hθ hθ' q m (start n)
  have he : candidate q (m-1) (start n) = (reachDegree q (1/n) (m-1) 1)^2 := by
    have := between_nonempty hn
    unfold candidate joint
    simp [dLeft,dRight,whole_start,degree,removed,sq]
  rw [he,show assigned q m (start n) = 0 by simp [assigned,start],zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left (endpoint_estimate hn (by omega) hM) (by positivity))


end SparseColours.Occ.Slope
