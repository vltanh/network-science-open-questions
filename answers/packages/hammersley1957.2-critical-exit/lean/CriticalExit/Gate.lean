module

public import CriticalExit.Critical

@[expose] public section

open Finset
open scoped Classical
namespace CriticalExit


open Filter
namespace Medium
variable {V I : Type*} (G : Medium V I) {x y z : V} {m n : ℕ}

theorem layers_nonempty (hf : ∀ U : Finset V, U.Nonempty →
    ∃ u ∈ U, ∃ v ∉ U, ∃ i, (G.edge i).allows u v) (x : V) (n : ℕ) :
    (G.layer x n).Nonempty := by
  obtain ⟨u,hu,v,hv,_,he⟩ := hf (G.ball x n) ⟨x,G.center x n⟩
  exact ⟨v,mem_sdiff.mpr ⟨G.one_more hu he,hv⟩⟩

lemma ball_add (hy : y ∈ G.ball x n) (hz : z ∈ G.ball y m) :
    z ∈ G.ball x (n+m) := by
  induction m generalizing z with
  | zero =>
    have h : z = y := by simpa [ball] using hz
    exact h ▸ hy
  | succ m ih =>
    rcases (G.ball_step y m z).mp hz with h|⟨_,h,_,he⟩
    · exact G.ball_grow x _ (ih h)
    exact G.one_more (ih h) he

lemma previous (hy : y ∈ G.layer x (n+1)) :
    ∃ z ∈ G.layer x n, ∃ i, (G.edge i).allows z y := by
  obtain ⟨h,nh⟩ := mem_sdiff.mp hy
  obtain ⟨z,hz,i,he⟩ := ((G.ball_step x _ y).mp h).resolve_left nh
  exact ⟨z,mem_sdiff.mpr ⟨hz,fun e => nh (G.one_more e he)⟩,i,he⟩

theorem layer_split (h : y ∈ G.layer x (n+1+m)) :
    ∃ z ∈ G.layer x n, y ∈ G.layer z m := by
  induction m generalizing y with
  | zero =>
    obtain ⟨z,hz,_,e⟩ := G.previous h
    exact ⟨z,hz,mem_sdiff.mpr ⟨G.one_more (G.center _ _) e,fun k =>
      (mem_sdiff.mp h).2 (G.ball_add (mem_sdiff.mp hz).1 k)⟩⟩
  | succ m ih =>
    obtain ⟨u,hu,_,e⟩ := G.previous h
    obtain ⟨z,hz,k⟩ := ih hu
    exact ⟨z,hz,mem_sdiff.mpr ⟨G.one_more (mem_sdiff.mp k).1 e,fun l =>
      (mem_sdiff.mp h).2 (G.ball_add (mem_sdiff.mp hz).1 l)⟩⟩

theorem gate_add (a : ∀ v, #(G.layer v n) ≤ 1) (b : ∀ v, #(G.layer v m) ≤ 1)
    (v : V) : #(G.layer v (n+1+m)) ≤ 1 := by
  refine card_le_one.mpr fun y hy z hz => ?_
  obtain ⟨u,hu,ku⟩ := G.layer_split hy
  obtain ⟨w,hw,kw⟩ := G.layer_split hz
  have e : u = w := card_le_one.mp (a v) _ hu _ hw
  subst w
  exact card_le_one.mp (b u) _ ku _ kw

theorem gate_sufficient (x : V) (hp : 0 < G.critical x)
    (infinite : ∀ n, (G.layer x n).Nonempty) (one : ∀ v, #(G.layer v n) ≤ 1) :
    liminf (G.response (G.critical x)) atTop = 1 := by
  have cofinal (N : ℕ) : ∃ k ≥ N, ∀ v, #(G.layer v k) ≤ 1 := by
    induction N with
    | zero => exact ⟨n,Nat.zero_le _,one⟩
    | succ N ih =>
      obtain ⟨k,hk,h⟩ := ih
      exact ⟨n+1+k,by omega,G.gate_add one h⟩
  refine (limit_test _).mpr ⟨?_,?_⟩
  · intro t ht N
    obtain ⟨k,hk,h⟩ := cofinal N
    refine ⟨k,hk,iSup_le fun v => EReal.coe_le_coe_iff.mpr ?_⟩
    rw [← avg_count]
    refine le_trans (b := (1:ℝ)) ?_ ht.le
    rw [← avg_const (G.critical x) 1 (G.incident (G.ball v k))]
    exact avg_mono (G.critical_range x) fun o _ => by
      exact_mod_cast (card_filter_le _ _).trans (h v)
  · intro t ht
    exact ⟨0,fun k _ => lt_of_lt_of_le (by exact_mod_cast ht) (G.at_threshold x hp infinite k)⟩

theorem endpoint (x : V) (hp : G.critical x = 1)
    (infinite : ∀ n, (G.layer x n).Nonempty) :
    liminf (G.response (G.critical x)) atTop = 1 ↔ ∃ n, ∀ v, #(G.layer v n) ≤ 1 := by
  constructor
  · intro h
    rw [hp] at h
    obtain ⟨n,_,hn⟩ := ((limit_test _).mp h).1 (3/2) (by norm_num) 0
    refine ⟨n,fun v => ?_⟩
    have hh := (le_iSup (fun u : V =>
      (exits G.edge (G.incident (G.ball u n)) 1 (G.ball u n) (G.layer u n) u : EReal)) v).trans hn
    have e := (G.layer_bound ⟨zero_le_one,le_rfl⟩ v n).trans (EReal.coe_le_coe_iff.mp hh)
    rw [one_pow,mul_one] at e
    have u : (#(G.layer v n) : ℝ) < 2 := by linarith
    have : #(G.layer v n) < 2 := by exact_mod_cast u
    omega
  · rintro ⟨n,h⟩
    exact G.gate_sufficient x (hp.symm ▸ zero_lt_one) infinite h

end Medium
end CriticalExit
