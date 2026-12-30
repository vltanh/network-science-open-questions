module

public import FiberBound.Renewal
public import FiberBound.TransferGain

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound.Interval

open MeasureTheory Relation Renewal

variable {G V Ω : Type} [Group G]
variable {R B : V → V → Prop} {M : V → Prop} {e : G ≃ V} {S : Finset G}

/-- A flagged vertex can be reached by an open path of length at most n. -/
def near (B : V → V → Prop) (M : V → Prop) (v : V) : ℕ → Prop
  | 0 => M v
  | n+1 => M v ∨ ∃ w, B v w ∧ near B M w n

lemma near_succ {v : V} {n : ℕ} (h : near B M v n) : near B M v (n+1) := by
  induction n generalizing v with
  | zero => exact Or.inl h
  | succ n ih =>
    rcases h with hv|⟨w,hw,hm⟩
    · exact Or.inl hv
    · exact Or.inr ⟨w,hw,ih hm⟩

lemma near_mono {v : V} {n m : ℕ} (h : near B M v n) (hn : n ≤ m) : near B M v m := by
  induction hn with
  | refl => exact h
  | step _ ih => exact near_succ ih

lemma near_path {v w : V} (h : ReflTransGen B v w) (hw : M w) : ∃ n, near B M v n := by
  refine h.head_induction_on (motive := fun x _ => ∃ n, near B M x n) ⟨0,hw⟩ ?_
  rintro x y hxy _ ⟨n,hn⟩
  exact ⟨n+1,Or.inr ⟨y,hxy,hn⟩⟩

lemma near_equiv {B' : V → V → Prop} {M' : V → Prop} (π : Equiv.Perm V)
    (hb : ∀ v w, B' (π v) (π w) ↔ B v w) (hm : ∀ v, M' (π v) ↔ M v) (v : V) (n : ℕ) :
    near B' M' (π v) n ↔ near B M v n := by
  induction n generalizing v with
  | zero => exact hm _
  | succ n ih =>
    rw [near,near,hm]
    refine or_congr_right ?_
    constructor
    · rintro ⟨w,hw,hw'⟩
      obtain ⟨y,rfl⟩ := π.surjective w
      exact ⟨y,(hb _ _).mp hw,(ih y).mp hw'⟩
    · rintro ⟨w,hw,hw'⟩
      exact ⟨π w,(hb _ _).mpr hw,(ih w).mpr hw'⟩

lemma near_meas [Countable V] [MeasurableSpace Ω] {D : Ω → V → V → Prop} {P : Ω → V → Prop}
    (hd : ∀ v w, MeasurableSet {ω | D ω v w}) (hp : ∀ v, Measurable fun ω => P ω v)
    (v : V) (n : ℕ) : Measurable fun ω => near (D ω) (P ω) v n := by
  induction n generalizing v with
  | zero => exact hp _
  | succ n ih =>
    simp only [near]
    exact (hp v).or (Measurable.exists fun w =>
      (measurableSet_setOfPred.mp (hd v w)).and (ih w))

/-- Directions shortening distance to a flag. -/
def choices (e : G ≃ V) (S : Finset G) (B : V → V → Prop) (M : V → Prop) (v : V) : Finset G :=
  S.filter fun s => B v (nextVertex e s v) ∧
    ∃ n, near B M (nextVertex e s v) n ∧ ¬ near B M v n

def pick (K : Finset G) : G :=
  if h : K.Nonempty then Classical.choose h else 1

lemma pick_mem {K : Finset G} (hk : K.Nonempty) : pick K ∈ K := by
  rw [pick,dite_eq_left hk]
  exact Classical.choose_spec hk

/-- The same choice function on generator sets is used at every vertex. -/
def arrow (e : G ≃ V) (S : Finset G) (B : V → V → Prop) (M : V → Prop) (v w : V) :=
  let K := choices e S B M v
  K.Nonempty ∧ nextVertex e (pick K) v = w

lemma arrow_spec {v w : V} (h : arrow e S B M v w) :
    B v w ∧ ∃ n, near B M w n ∧ ¬near B M v n := by
  rw [← h.2]
  exact (mem_filter.mp (pick_mem h.1)).2

lemma arrow_asymm {v w : V} (h : arrow e S B M v w) : ¬arrow e S B M w v := by
  intro h'
  obtain ⟨n,hn,hn'⟩ := (arrow_spec h).2
  obtain ⟨m,hm,hm'⟩ := (arrow_spec h').2
  rcases le_total n m with hnm|hmn
  · exact hm' (near_mono hn hnm)
  · exact hn' (near_mono hm hmn)

lemma arrow_near {v w : V} (h : arrow e S B M v w) {n : ℕ} (hv : near B M v (n+1)) :
    near B M w n := by
  obtain ⟨m,hm,hm'⟩ := (arrow_spec h).2
  exact near_mono hm (Nat.le_of_not_gt fun h' => hm' (near_mono hv h'))

lemma choices_nonempty (he : cayley R e S) (hb : ∀ v w, B v w → R v w) {v : V}
    (hv : ∃ n, near B M v n) (hu : ¬M v) : (choices e S B M v).Nonempty := by
  have hh := Nat.find_spec hv
  cases hn : Nat.find hv with
  | zero => rw [hn] at hh; exact (hu hh).elim
  | succ n =>
    rw [hn] at hh
    obtain ⟨w,hw,hm⟩ := Or.resolve_left hh hu
    let s := (e.symm v)⁻¹ * e.symm w
    have hs : s ∈ S := (he.2.2.2 _ _).mp (by simpa using hb _ _ hw)
    have heq : nextVertex e s v = w := by simp [s,nextVertex]
    refine ⟨s,mem_filter.mpr ⟨hs,?_⟩⟩
    rw [heq]
    exact ⟨hw,n,hm,Nat.find_min hv (by omega)⟩

lemma arrow_closed (he : cayley R e S) (hb : ∀ v w, B v w → R v w) {K : Finset V}
    (hc : ∀ v ∈ K, ∀ w, arrow e S B M v w → w ∈ K)
    {v : V} (hv : v ∈ K) {n : ℕ} (hn : near B M v n) : ∃ w ∈ K, M w := by
  induction n generalizing v with
  | zero => exact ⟨v,hv,hn⟩
  | succ n ih =>
    by_cases h : M v
    · exact ⟨v,hv,h⟩
    have ha : arrow e S B M v (nextVertex e (pick (choices e S B M v)) v) :=
      ⟨choices_nonempty he hb ⟨_,hn⟩ h,rfl⟩
    exact ih (hc _ hv _ ha) (arrow_near ha hn)

lemma arrow_move {B' : V → V → Prop} {M' : V → Prop} (e : G ≃ V) (S : Finset G) (g : G)
    (hb : ∀ v w, B' (move e g v) (move e g w) ↔ B v w)
    (hm : ∀ v, M' (move e g v) ↔ M v) (v w : V) :
    arrow e S B' M' (move e g v) (move e g w) ↔ arrow e S B M v w := by
  have h : choices e S B' M' (move e g v) = choices e S B M v := by
    ext s
    simp only [choices,mem_filter,next_comm,hb,near_equiv _ hb hm]
  simp only [arrow,h,next_comm,Equiv.apply_eq_iff_eq]

lemma arrow_meas [Countable V] [MeasurableSpace Ω] {D : Ω → V → V → Prop} {P : Ω → V → Prop}
    (hd : ∀ v w, MeasurableSet {ω | D ω v w}) (hp : ∀ v, Measurable fun ω => P ω v)
    (e : G ≃ V) (S : Finset G) (v w : V) :
    MeasurableSet {ω | arrow e S (D ω) (P ω) v w} := by
  let : Countable G := e.countable_iff.mpr inferInstance
  have hm (s : G) : Measurable fun ω => s ∈ choices e S (D ω) (P ω) v := by
    simp only [choices,mem_filter]
    exact measurable_const.and ((measurableSet_setOfPred.mp (hd _ _)).and
      (Measurable.exists fun n => (near_meas hd hp _ n).and (near_meas hd hp _ n).not))
  have eq : (fun ω => arrow e S (D ω) (P ω) v w) =
      fun ω => ∃ K : Finset G, (∀ s, s ∈ choices e S (D ω) (P ω) v ↔ s ∈ K) ∧
        K.Nonempty ∧ nextVertex e (pick K) v = w := by
    ext ω
    exact ⟨fun h => ⟨_,fun _ => Iff.rfl,h⟩,fun ⟨K,hK,h⟩ => by
      unfold arrow
      rw [Finset.ext hK]
      exact h⟩
  apply measurableSet_setOfPred.mpr
  rw [eq]
  exact Measurable.exists fun K => (Measurable.forall fun s => (hm s).iff measurable_const).and
    measurable_const

end FiberBound.Interval
