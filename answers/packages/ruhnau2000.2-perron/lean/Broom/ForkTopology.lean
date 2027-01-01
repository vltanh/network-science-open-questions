module

public import Broom.Prefix
public import Broom.ForkEstimates
public import Broom.Normalization

@[expose] public section
open Finset Filter Topology
noncomputable section

namespace Broom

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {o a b : V} {L : Finset V} {p : ℕ → V} {i : ℕ} {x : ℝ} {w : V → ℝ}

lemma BroomPrefix.tipSet (F : BroomPrefix G o L p i) (hab : a ≠ b) (ha : a ∉ L)
    (hb : b ∉ L) (free : ∀ j, j ≤ i → a ≠ p j ∧ b ≠ p j)
    (aa : G.Adj (p i) a) (ab : G.Adj (p i) b) :
    i+8 ≤ Fintype.card V ∧ (Fintype.card V = i+8 →
      prefixRest L p i = {p i,a,b} ∧ G.neighborFinset (p i) = {p (i-1),a,b}) := by
  have ins : ({p i,a,b} : Finset V) ⊆ prefixRest L p i := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨F.endpoint,mem_prefixRest.mpr ⟨ha,fun j hj => (free j hj.le).1⟩,
      mem_prefixRest.mpr ⟨hb,fun j hj => (free j hj.le).2⟩⟩
  obtain ⟨ai,bi⟩ := free i le_rfl
  have card : #({p i,a,b} : Finset V) = 3 := by
    simp [ai.symm,bi.symm,hab]
  have low := card_le_card ins
  have t := F.tailCard
  refine ⟨by omega,fun hn => ?_⟩
  have e := (eq_of_subset_of_card_le ins (by omega)).symm
  refine ⟨e,?_⟩
  ext v
  simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_singleton]
  constructor
  · intro h
    by_cases s : v ∈ prefixRest L p i
    case neg => exact Or.inl (F.boundary F.endpoint s h).2
    rw [e, mem_insert, mem_insert, mem_singleton] at s
    exact Or.inr (s.resolve_left h.ne.symm)
  · rintro (rfl|rfl|rfl)
    · exact F.front
    · exact aa
    · exact ab

lemma Peak.nonleaf (E : Peak G o x w) (hx : x ≤ 2501/1000)
    (h : G.Adj a b) (ne : G.neighborFinset b ≠ {a}) : 47/100 * w a ≤ w b := by
  have m : a ∈ G.neighborFinset b := (G.mem_neighborFinset _ _).mpr h.symm
  have no : ¬ G.neighborFinset b ⊆ {a} := fun sub =>
    ne (Subset.antisymm sub (singleton_subset_iff.mpr m))
  obtain ⟨c, hc,notmem⟩ := not_subset.mp no
  have ha : a ≠ c := (show c ≠ a from mt mem_singleton.mpr notmem).symm
  have sub : ({a,c} : Finset V) ⊆ G.neighborFinset b :=
    insert_subset m (singleton_subset_iff.mpr hc)
  have z := sum_le_sum_of_subset_of_nonneg (f := w) sub (fun v _ _ => (E.pos v).le)
  rw [sum_pair ha, E.equation] at z
  have e := E.stepBound hx ((G.mem_neighborFinset _ _).mp hc)
  linarith [E.pos b,mul_le_mul_of_nonneg_right hx (E.pos b).le]

lemma BroomPrefix.terminalWeightIdentity (F : BroomPrefix G o L p i) (E : Peak G o x w)
    {q : ℝ} (hq : 0 < q) (hx : x = q + 1/q) :
    (1-q^2)*(w (p i)-q^i) = (1-(q^i)^2)*(w (p i)-q*w (p (i-1))) :=
  Fork.terminalIdentity hq hx (fun j => w (p j)) (by rw [F.root,E.root])
    i (show 1 ≤ i from le_trans (by decide) F.len) (fun _ h => F.recurrence E h)

/-- A sufficiently deep branch has larger cost unless it is a terminal
pair of leaves exhausting the graph. See `lem:otherfork`. -/
theorem otherForkBound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : V) (x : ℝ) (w : V → ℝ) (E : Peak G o x w)
    (L : Finset V) (p : ℕ → V) (i : ℕ) (F : FirstFork G o L p i)
    (hi : 12 ≤ i) (hx : |x - 5/2| < 1/1000)
    (h : ¬ RootFork G o (Fintype.card V - 8)) :
    4 + 128 / 2 ^ Fintype.card V < ∑ v, w v := by
  obtain ⟨a,b,hab,ha,hb,free,aa,ab⟩ := F.fork
  have B := F.toBroomPrefix
  obtain ⟨H,K,_⟩ := B.forkBounds E hab ha hb free aa ab
  obtain ⟨low,tip⟩ := B.tipSet hab ha hb free aa ab
  obtain ⟨s,t⟩ := abs_lt.mp hx
  have high : x ≤ 2501/1000 := by linarith
  have xp : 0 < x := by linarith
  obtain ⟨q,hq,hu,xe⟩ := rayParameter (show 2 < x by linarith)
  obtain ⟨hd,main⟩ := B.conservation E hq hu xe
  have f : w (p (i-1)) + 2*w (p i)/x ≤ x*w (p i) := by
    have ad := E.neighborBound aa.symm
    have bd := E.neighborBound ab.symm
    have ux : 2*w (p i)/x ≤ w a+w b := (div_le_iff₀ xp).mpr (by linarith)
    linarith
  obtain ⟨qh,xh,d,dl⟩ := Fork.forkSide hq hu xe (E.pos _) f i hd
  rw [hd] at dl main
  have a' := E.stepBound high aa
  have b' := E.stepBound high ab
  have floor := Fork.weightFloor hi hq qh (E.bound _) (E.pos _) d dl (B.terminalWeightIdentity E hq xe)
  obtain ⟨base,more⟩ := Fork.penaltyFloor hi hq qh xh (by linarith) (E.pos _) (E.pos _)
    (show w (p (i-1)) + (w a+w b) ≤ x*w (p i) by linarith)
    (show w (p i) + (w a+w b) ≤ prefixMass w L p i by linarith) main
  apply lt_sub_iff_add_lt'.mp
  rw [div_lt_iff₀ (by positivity), mul_comm]
  by_cases hn : Fintype.card V = i+8
  · have j : 869/1000*w (p i) ≤ w a+w b := by
      by_cases la : G.neighborFinset a = {p i}
      · by_cases lb : G.neighborFinset b = {p i}
        · exfalso
          have e : Fintype.card V - 8 = i := by omega
          rw [e] at h
          exact h ⟨hn,L,p,a,b,B,hab,ha,hb,free,la,lb,(tip hn).2⟩
        linarith [E.nonleaf high ab lb]
      linarith [E.nonleaf high aa la]
    rw [hn, pow_add]
    linarith [mul_lt_mul_of_pos_left (more j) (show (0:ℝ) < 2^i by positivity)]
  · have r := base (by linarith)
    have sz : i+9 ≤ Fintype.card V := by omega
    have pp := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) sz
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right pp (by linarith [E.pos (p i)]))
    rw [pow_add]
    linarith [mul_lt_mul_of_pos_left r (show (0:ℝ) < 2^i by positivity)]

lemma RootFork.window (F : RootFork G o i) (E : Peak G o x w) :
    5/2 < x ∧ 1/2 - (i+6:ℝ)*(1/2:ℝ)^(i-1) ≤ 2^i*((∑ v,w v)-4) ∧
      2^i*((∑ v,w v)-4) < 1/2 := by
  obtain ⟨hn,L,p,a,b,B,hab,ha,hb,free,la,lb,last⟩ := F
  have len := B.len
  have aa : G.Adj (p i) a := ((G.mem_neighborFinset a _).mp (la ▸ mem_singleton_self _)).symm
  have ab : G.Adj (p i) b := ((G.mem_neighborFinset b _).mp (lb ▸ mem_singleton_self _)).symm
  have sum : (∑ u ∈ G.neighborFinset o, w u) = x := by rw [E.equation,E.root,mul_one]
  have xp : 0 < x := by
    rw [← sum]
    apply sum_pos (fun v _ => E.pos v)
    rw [B.neighbors]
    exact insert_nonempty _ _
  have sq : 6 ≤ x^2 := by
    have eq := sum_le_sum (s := G.neighborFinset o)
      (f := fun _ => (1:ℝ)) (g := fun v => x*w v) (by
        intro v hv
        rw [← E.root]
        exact E.neighborBound ((G.mem_neighborFinset o v).mp hv).symm)
    rw [← mul_sum,sum,sum_const,nsmul_eq_mul,B.neighbors,
      card_insert_of_notMem (B.off _ (by omega)),B.leaves] at eq
    norm_num at eq
    linarith
  obtain ⟨q,hq,hu,xe⟩ := rayParameter (show 2 < x by nlinarith)
  have wa := E.equation a
  have wb := E.equation b
  rw [la,sum_singleton] at wa
  rw [lb,sum_singleton] at wb
  have pair : w a+w b = 2*w (p i)/x := by
    apply (eq_div_iff xp.ne').mpr
    linarith
  have hz := E.equation (p i)
  obtain ⟨ne1,ne2⟩ := free (i-1) (by omega)
  rw [last,sum_insert (show p (i-1) ∉ ({a,b}:Finset V) by simp [ne1.symm,ne2.symm]),
    sum_pair hab,pair] at hz
  have hW := (B.forkBounds E hab ha hb free aa ab).2.2 hn
  rw [add_assoc,pair] at hW
  obtain ⟨hd,main⟩ := B.conservation E hq hu xe
  rw [← hW] at main
  obtain ⟨qh,xh,_,dl⟩ := Fork.forkSide hq hu xe (E.pos _) hz.le i hd
  have formula := Fork.forkWeight hq xe hz (B.terminalWeightIdentity E hq xe) hu
  have cost := Fork.costWindow hq qh xe xh (E.pos _) (E.pos _) hd hz main
  have close : 1-2*q ≤ (1/2:ℝ)^(i-1) := by
    rw [hd] at dl
    exact dl.trans ((mul_le_of_le_one_right (by positivity)
      (by linarith [E.bound (p i),mul_pos hq (E.pos (p (i-1)))])).trans
      (pow_le_pow_left₀ hq.le qh.le _))
  exact ⟨xh,Fork.scaledCost hq qh xe formula close cost⟩

/-- The terminal pair places the cost strictly below the comparison value.
See `lem:forkcost`. -/
theorem forkCost {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : V) (x : ℝ) (w : V → ℝ) (E : Peak G o x w)
    (i : ℕ) (F : RootFork G o i) :
    5/2 < x ∧ (∑ v, w v) < 4 + 128 / 2 ^ Fintype.card V := by
  obtain ⟨t,_,u⟩ := F.window E
  refine ⟨t,?_⟩
  rw [F.1, ← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity),pow_add]
  linarith

/-- The separation from mass four has leading constant 128, uniformly
over peak-normalized forked brooms of large order. See `lem:forkcost`. -/
theorem forkLimit :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (o : V) (x : ℝ) (w : V → ℝ)
      (_E : Peak G o x w) (i : ℕ) (_F : RootFork G o i) (_hn : N ≤ Fintype.card V),
      |2 ^ Fintype.card V * ((∑ v, w v) - 4) - 128| < ε := by
  intro ε hp
  have base := tendsto_self_mul_const_pow_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have geo := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have t : Tendsto (fun j : ℕ => (j+7:ℝ)*(1/2:ℝ)^j) atTop (𝓝 0) := by
    simpa only [add_mul, mul_zero, add_zero] using base.add (geo.const_mul 7)
  obtain ⟨m,hm⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds
    (show (0:ℝ) < ε/256 by positivity)))
  refine ⟨m+9,?_⟩
  intro V _ _ G _ o x w E i F hn
  obtain ⟨_,left,right⟩ := F.window E
  have h := F.1
  have p : m ≤ i-1 := by omega
  have r : ((↑(i-1:ℕ):ℝ)+7)*(1/2:ℝ)^(i-1) < ε/256 := hm _ p
  rw [Nat.cast_sub (show 1 ≤ i by omega),Nat.cast_one] at r
  rw [h,pow_add,abs_lt]
  constructor <;> linarith

end Broom
