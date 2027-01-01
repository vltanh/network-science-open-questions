module

public import Broom.DeepLayer

@[expose] public section
open Finset
open SimpleGraph
noncomputable section

namespace Broom

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {o u v a b : V} {w : V → ℝ} {x : ℝ} {L : Finset V}

private lemma stemUpper (E : Peak G o x w) (C : G.Connected)
    (hx : 2 ≤ x) (up : x ≤ 2501/1000) (hm : ∑ z ∈ deepLayer G o, w z ≤ 502/1000)
    (hn : 5 ≤ #(deepLayer G o)) (hu : G.Adj o u)
    (hedge : ∀ a b, G.Adj o a → b ∈ deepLayer G o → G.Adj a b → a = u ∧ b = v) :
    w u ≤ 53/100 := by
  obtain ⟨f,W⟩ := rootingExists C o
  have H : Below o f u (deepLayer G o) := by
    refine ⟨fun h => (mem_deepLayer.mp h).2 hu, ?_⟩
    intro b hb
    obtain ⟨ne,k⟩ := mem_deepLayer.mp hb
    have e := (W.adj _ ne).symm
    refine ⟨ne,?_⟩
    by_cases a : G.Adj o (f b)
    · exact Or.inl (hedge _ _ a hb e).1
    exact Or.inr (mem_deepLayer.mpr ⟨fun eq => k (eq ▸ e),a⟩)
  have t := (pathTree x hx _ _ _ _ _ (W.forest E le_rfl H)).2
  rw [Nat.add_sub_of_le (childCount f u _)] at t
  have h : 95/100 < pathMass x #(deepLayer G o) := by
    have b := (pathAntitone 5).2.1 hx (show (2:ℝ) ≤ 2501/1000 by norm_num) up
    apply lt_of_lt_of_le _ (b.trans ((massStrict hx).monotone hn))
    norm_num [pathMass,pathRatio]
  linarith only [t,hm,mul_lt_mul_of_pos_right h (E.pos u)]

private lemma pairNeighbors (E : Peak G o x w) (hx : x ≤ 2501/1000)
    (first : ∀ a ∈ L, G.Adj o a) (inside : ∀ a ∈ L, G.neighborFinset a ⊆ insert o L)
    (ha : a ∈ L) (hb : b ∈ L) (e : G.Adj a b) :
    G.neighborFinset a = {o,b} := by
  have ao := (first _ ha).symm
  have ob := first _ hb
  have m := (G.mem_neighborFinset _ _).mpr ao
  have n := (G.mem_neighborFinset _ _).mpr e
  refine Finset.Subset.antisymm ?_ (insert_subset m (singleton_subset_iff.mpr n))
  intro c hc
  rcases mem_insert.mp (inside _ ha hc) with rfl|l
  · exact mem_insert_self _ _
  by_cases cb : c = b
  · exact mem_insert_of_mem (mem_singleton.mpr cb)
  exfalso
  have oc := first _ l
  have s : ({c,o,b}:Finset V) ⊆ G.neighborFinset a :=
    insert_subset hc (insert_subset m (singleton_subset_iff.mpr n))
  have t := sum_le_sum_of_subset_of_nonneg s (fun z _ _ => (E.pos z).le)
  rw [sum_insert (by simp [oc.symm.ne,cb] : c ∉ ({o,b}:Finset V)),
    sum_pair ob.ne, E.equation] at t
  have u := E.pairStep hx ob.symm e.symm ao.ne.symm
  have v := E.pairStep hx oc.symm ((G.mem_neighborFinset _ _).mp hc).symm ao.ne.symm
  linarith only [t,u,v,E.root,E.bound a,mul_le_mul_of_nonneg_right hx (E.pos a).le]

private lemma allLeaves (E : Peak G o x w) (hx : |x - 5/2| < 1/1000)
    (first : ∀ a ∈ L, G.Adj o a) (inside : ∀ a ∈ L, G.neighborFinset a ⊆ insert o L)
    (lo : 196/100 ≤ ∑ z ∈ L, w z) (hi : ∑ z ∈ L, w z ≤ 202/100) :
    ∀ a ∈ L, G.neighborFinset a = {o} := by
  obtain ⟨l,h⟩ := abs_lt.mp hx
  have up : x ≤ 2501/1000 := by linarith
  intro a ha
  refine eq_singleton_iff_unique_mem.mpr ⟨(G.mem_neighborFinset _ _).mpr (first _ ha).symm, ?_⟩
  intro b e
  rcases mem_insert.mp (inside _ ha e) with r|hb
  · exact r
  exfalso
  have ab := (G.mem_neighborFinset _ _).mp e
  have pa := pairNeighbors E up first inside ha hb ab
  have pb := pairNeighbors E up first inside hb ha ab.symm
  have ma := E.equation a
  have mb := E.equation b
  rw [pa, sum_pair (first _ hb).ne, E.root] at ma
  rw [pb, sum_pair (first _ ha).ne, E.root] at mb
  have pr := add_nonneg (E.pos a).le (E.pos b).le
  have low : 133/100 ≤ w a + w b := by
    linarith only [ma,mb,mul_le_mul_of_nonneg_right up pr]
  have high : w a + w b ≤ 134/100 := by
    linarith only [ma,mb,mul_le_mul_of_nonneg_right l.le pr]
  let R := (L.erase a).erase b
  have t : ∑ z ∈ R, w z = (∑ z ∈ L, w z) - w a - w b := by
    rw [sum_erase_eq_sub (mem_erase.mpr ⟨ab.symm.ne,hb⟩ : b ∈ L.erase a),
      sum_erase_eq_sub ha]
  have nz : R.Nonempty := by
    by_contra! eq
    rw [eq, sum_empty] at t
    linarith only [lo,high,t]
  have bound (z : V) (hz : z ∈ R) : 399/1000 ≤ w z := by
    have f := E.stepBound up (first _ (mem_erase.mp (mem_erase.mp hz).2).2)
    rwa [E.root, mul_one] at f
  have count := sum_le_sum bound
  rw [sum_const, nsmul_eq_mul] at count
  have two : (#R:ℝ) < 2 := by linarith only [count,t,hi,low]
  have one : #R ≤ 1 := Nat.le_of_lt_succ (by exact_mod_cast two : #R < 2)
  obtain ⟨c,hc⟩ := nz
  have single := eq_singleton_iff_unique_mem.mpr ⟨hc,fun z hz => card_le_one.mp one _ hz _ hc⟩
  obtain ⟨cb,ca,cl⟩ := (show c ≠ b ∧ c ≠ a ∧ c ∈ L by simpa [R,and_assoc] using hc)
  have leaf : G.neighborFinset c = {o} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨(G.mem_neighborFinset _ _).mpr (first _ cl).symm, ?_⟩
    intro z hz
    rcases mem_insert.mp (inside _ cl hz) with r|zl
    · exact r
    have adj := (G.mem_neighborFinset _ _).mp hz
    have m := (G.mem_neighborFinset _ _).mpr adj.symm
    have co := (first _ cl).symm.ne
    have za : z ≠ a := by rintro rfl; simp [pa,co,cb] at m
    have zb : z ≠ b := by rintro rfl; simp [pb,co,ca] at m
    exact False.elim (adj.ne (card_le_one.mp one _ hc _ (mem_erase.mpr
      ⟨zb,mem_erase.mpr ⟨za,zl⟩⟩)))
  have mc := E.equation c
  rw [leaf, sum_singleton, E.root] at mc
  rw [single, sum_singleton] at t
  linarith only [mc,t,lo,high,mul_le_mul_of_nonneg_right l.le (E.pos c).le]

private lemma stemData (E : Peak G o x w) (C : G.Connected)
    (hx : |x - 5/2| < 1/1000) (hm : ∑ z ∈ deepLayer G o, w z ≤ 502/1000)
    (hn : 5 ≤ #(deepLayer G o)) :
    ∃ (L : Finset V) (u v : V), #L = 5 ∧ u ∉ L ∧ v ∈ deepLayer G o ∧ G.Adj o u ∧
      G.neighborFinset o = insert u L ∧ G.neighborFinset u = {o,v} ∧
      ∀ b ∈ L, G.neighborFinset b = {o} := by
  obtain ⟨lo,hi⟩ := abs_lt.mp hx
  have up : x ≤ 2501/1000 := by linarith
  obtain ⟨u,v,hu,hv,e,low,hedge⟩ := E.uniqueDeepEdge C up hm (by omega)
  have high := stemUpper E C (by linarith) up hm hn hu hedge
  let L := (G.neighborFinset o).erase u
  have first (a : V) (ha : a ∈ L) := (G.mem_neighborFinset _ _).mp (mem_erase.mp ha).2
  have no (a : V) (ha : a ∈ L) : ¬G.Adj u a := by
    intro f
    have t := E.pairStep up hu.symm f (first _ ha).ne
    linarith only [t,high,E.stepBound up (first _ ha),E.root]
  have mem := (G.mem_neighborFinset _ _).mpr hu
  have inside (a : V) (ha : a ∈ L) : G.neighborFinset a ⊆ insert o L := by
    intro b hb
    by_cases bo : b = o
    · exact mem_insert.mpr (Or.inl bo)
    have f := (G.mem_neighborFinset _ _).mp hb
    have ob : G.Adj o b := by
      by_contra nb
      exact (mem_erase.mp ha).1 (hedge _ _ (first _ ha) (mem_deepLayer.mpr ⟨bo,nb⟩) f).1
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun eq => no _ ha (eq ▸ f.symm),
      (G.mem_neighborFinset _ _).mpr ob⟩)
  have l : ∑ z ∈ L, w z = x - w u := by rw [sum_erase_eq_sub mem, E.first]
  have leaves := allLeaves E hx first inside (by linarith) (by linarith)
  have ca : (#L:ℝ) = x*(∑ z ∈ L, w z) := by
    have h (z : V) (hz : z ∈ L) : 1 = x*w z := by
      have r := E.equation z
      rwa [leaves z hz, sum_singleton, E.root] at r
    have b := sum_congr rfl h
    rwa [sum_const, nsmul_eq_mul, mul_one, ← mul_sum] at b
  have lr : 4 < (#L:ℝ) := by
    have h := mul_le_mul (show 2499/1000 ≤ x by linarith)
      (show 196/100 ≤ ∑ z ∈ L, w z by linarith) (by norm_num) (by linarith)
    linarith
  have ur : (#L:ℝ) < 6 := by
    have h := mul_le_mul up (show ∑ z ∈ L, w z ≤ 202/100 by linarith)
      (sum_nonneg (fun z _ => (E.pos z).le)) (by norm_num)
    linarith
  have lc : #L = 5 := by
    have l1 : 4 < #L := by exact_mod_cast lr
    have u1 : #L < 6 := by exact_mod_cast ur
    omega
  refine ⟨L,u,v,lc,notMem_erase _ _,hv,hu,(insert_erase mem).symm,?_,leaves⟩
  refine Finset.Subset.antisymm ?_ (insert_subset ((G.mem_neighborFinset _ _).mpr hu.symm)
    (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr e)))
  intro b hb
  by_cases bo : b = o
  · exact mem_insert.mpr (Or.inl bo)
  have ub := (G.mem_neighborFinset _ _).mp hb
  have d : b ∈ deepLayer G o := mem_deepLayer.mpr ⟨bo,
    fun f => no _ (mem_erase.mpr ⟨ub.symm.ne,(G.mem_neighborFinset _ _).mpr f⟩) ub⟩
  exact mem_insert_of_mem (mem_singleton.mpr (hedge _ _ hu d ub).2)

/-- At large order the spectral and mass bounds determine all the neighbors
of the root and of its immediate neighbors. -/
lemma Peak.stem (E : Peak G o x w) (C : G.Connected)
    (hx : |x - 5/2| < 1/1000) (hs : ∑ z, w z ≤ 4 + 1/1000)
    (hn : 12 ≤ Fintype.card V) : ∃ L p, BroomPrefix G o L p 2 := by
  obtain ⟨lo,hi⟩ := abs_lt.mp hx
  have t : (G.degree o:ℝ) < 7 := by nlinarith [(E.starSquare C).1]
  have d : G.degree o < 7 := by exact_mod_cast t
  obtain ⟨L,u,v,lc,out,hv,hu,nr,nu,lf⟩ := stemData E C hx (by rw [E.deepMass]; linarith)
    (by rw [deepLayer_card]; omega)
  obtain ⟨vo,notV⟩ := mem_deepLayer.mp hv
  have ov : o ∉ L := fun h => G.notMem_neighborFinset_self o (nr.symm ▸ mem_insert_of_mem h)
  have vl : v ∉ L := fun h => notV ((G.mem_neighborFinset _ _).mp
    (nr.symm ▸ mem_insert_of_mem h))
  have vu : v ≠ u := fun eq => notV (eq ▸ hu)
  let p := fun j : ℕ => if j = 0 then o else if j = 1 then u else v
  refine ⟨L,p,le_rfl,lc,rfl,nr,lf,?_,?_,?_⟩
  · intro a ha b hb
    change a ≤ 2 at ha
    change b ≤ 2 at hb
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl <;>
      rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl|rfl|rfl <;>
      simp [p,hu.ne,hu.symm.ne,vo,vo.symm,vu,vu.symm]
  · intro j _
    dsimp [p]
    split
    · exact ov
    split
    · exact out
    exact vl
  · intro j hj
    rw [show j=0 by omega]
    exact nu

end Broom
