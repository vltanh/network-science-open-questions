module

public import LateClique.LastMass

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V : Type} [Fintype V] {d b i M t : ℕ} {G : Graph V} {x y : ℝ}

variable {a b' v w : V}

def liveEdge (d : ℕ) (a b : V) (G : Graph V) : Prop :=
  a ∈ active d univ G ∧ b ∈ active d univ G ∧ G a b

lemma single_endpoint (h : singles d G) (hp : (v,w) ∈ options d univ G) :
    v ∉ active d univ (link G v w) := by
  obtain ⟨_,_,hne,he⟩ := mem_options.mp hp
  have hh := h v
  simp [deg_link hne he]
  omega

lemma live_erase (s : Stage d i G) (h : singles d G) (hp : (v,w) ∈ options d univ G)
    (hl : liveEdge d a b' (link G v w)) :
    liveEdge d a b' G ∧ a ≠ v ∧ b' ≠ v ∧ a ≠ w ∧ b' ≠ w := by
  obtain ⟨ha,hb,he⟩ := hl
  have hv := single_endpoint h hp
  have hw := single_endpoint h (flip_option s.valid.simple hp)
  rw [link_comm] at hw
  have h1 : a ≠ v := by rintro rfl; contradiction
  have h2 : b' ≠ v := by rintro rfl; contradiction
  have h3 : a ≠ w := by rintro rfl; contradiction
  have h4 : b' ≠ w := by rintro rfl; contradiction
  have he' : G a b' := he.resolve_right fun h => h.elim (fun h => h1 h.1) (fun h => h3 h.1)
  have hm : active d univ (link G v w) ⊆ active d univ G :=
    active_le (fun _ _ => Or.inl)
  exact ⟨⟨hm ha,hm hb,he'⟩,h1,h2,h3,h4⟩

def hitEndpoint (a b z : V) : ℝ := (if z = a then 1 else 0) + (if z = b then 1 else 0)

lemma live_cost (s : Stage d i G) (h : singles d G) (hp : (v,w) ∈ options d univ G)
    (hl : liveEdge d a b' G) :
    indicator (liveEdge d a b') (link G v w) ≤
      1 - (hitEndpoint a b' v + hitEndpoint a b' w) := by
  unfold indicator
  split
  · rename_i he
    obtain ⟨_,h1,h2,h3,h4⟩ := live_erase s h hp he
    simp [hitEndpoint,h1.symm,h2.symm,h3.symm,h4.symm]
  have hab : a ≠ b' := by rintro rfl; exact s.valid.simple.1 _ hl.2.2
  obtain ⟨_,_,hne,he⟩ := mem_options.mp hp
  by_cases hv : v = a
  · subst v
    have hw : w ≠ b' := by rintro rfl; exact he hl.2.2
    simp [hitEndpoint,hab,hw,hne.symm]
  by_cases hv' : v = b'
  · subst v
    have hw : w ≠ a := by rintro rfl; exact he (s.valid.simple.2 _ _ hl.2.2)
    simp [hitEndpoint,hv,hw,hne.symm]
  by_cases hw : w = a
  · simp [hitEndpoint,hv,hv',hw,hab]
  simp [hitEndpoint,hv,hv',hw]
  split <;> simp

def shifted (d i : ℕ) := (i:ℝ) + 3*(d:ℝ)

lemma active_singles (h : singles d G) :
    #(active d univ G) = deficit d univ G := by
  rw [active_sum]
  have h1 (x) (hx : x ∈ active d univ G) : d - deg G x = 1 := by
    have hh := h x
    have ht := (mem_active.mp hx).2
    omega
  rw [sum_congr rfl h1]
  simp

lemma partners_large (s : Stage d i G) (h : singles d G) (ha : a ∈ active d univ G) :
    (#(options d univ G):ℝ) ≤ 2 * shifted d i * #(partners d univ G a) := by
  have h1 := card_partners ha
  have h2 := s.index
  rw [← active_singles h] at h2
  have ho : #(options d univ G) ≤ (2*i+1)^2 :=
    (card_options_upper _ _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have hl : 2*i ≤ #(partners d univ G a) + d := by omega
  have h0 : d^2 ≤ i / 10 := by have := s.large; omega
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast s.degree
  have h0' : 10*(d:ℝ)^2 ≤ i := by exact_mod_cast (by omega : 10*d^2 ≤ i)
  have hp : 2*(i:ℝ) - d ≤ #(partners d univ G a) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast hl
  refine le_trans (by exact_mod_cast ho : (#(options d univ G):ℝ) ≤ (2*(i:ℝ)+1)^2) ?_
  unfold shifted
  nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ (i:ℝ)+3*d by positivity),
    mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg i),one_le_pow₀ hd (n:=2)]

lemma live_hit_sum (s : Stage d i G) (h : singles d G) (hl : liveEdge d a b' G) :
    2 * (#(options d univ G):ℝ) ≤
      shifted d i * (∑ p ∈ options d univ G, (hitEndpoint a b' p.1 + hitEndpoint a b' p.2)) := by
  rw [endpoint_weight s]
  simp only [hitEndpoint,mul_add, mul_ite,mul_one,mul_zero,sum_add_distrib,
    sum_ite_eq',ite_eq_left hl.1,ite_eq_left hl.2.1]
  linarith [partners_large s h hl.1,partners_large s h hl.2.1]

lemma shifted_pos (s : Stage d i G) : 0 < shifted d i := by
  unfold shifted
  have := s.pos
  positivity

lemma live_average (s : Stage d (i+1) G) (h : singles d G) (a b : V) :
    (∑ p ∈ options d univ G, indicator (liveEdge d a b) (link G p.1 p.2)) /
      #(options d univ G) ≤ (shifted d i / shifted d (i+1))^2 * indicator (liveEdge d a b) G := by
  by_cases hl : liveEdge d a b G
  · have hsum := sum_le_sum (s := options d univ G)
      (fun p hp => live_cost s h (show (p.1,p.2) ∈ options d univ G from hp) hl)
    have hh := live_hit_sum s h hl
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at hsum
    rw [show indicator (liveEdge d a b) G = 1 by simp [indicator,hl],mul_one]
    refine le_trans (div_le_div_of_nonneg_right hsum s.card_pos.le) ?_
    have ho := s.card_pos
    have ht := shifted_pos s
    have hs : shifted d i = shifted d (i+1)-1 := by unfold shifted; push_cast; ring
    rw [hs]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hh ht.le]
  have hz (p : V × V) (hp : p ∈ options d univ G) :
      indicator (liveEdge d a b) (link G p.1 p.2) = 0 :=
    ite_eq_right (fun he => hl (live_erase s h hp he).1)
  rw [sum_eq_zero hz]
  simp [indicator,hl]

lemma live_bound (s : Stage d (M+t) G) (hm : 100*d^2 ≤ M)
    (h : singles d G) (a b : V) :
    run d (indicator (liveEdge d a b)) t G ≤
      (shifted d M / shifted d (M+t))^2 * indicator (liveEdge d a b) G := by
  induction t generalizing G with
  | zero =>
    rw [Nat.add_zero] at s ⊢
    simp [run,div_self (shifted_pos s).ne']
  | succ t ih =>
    rw [run,ite_eq_left s.live]
    have hs := hm.trans (Nat.le_add_right M t)
    have hsum := sum_le_sum (s := options d univ G) (fun p hp => ih (s.next hs hp) h.next)
    rw [← mul_sum] at hsum
    refine le_trans (div_le_div_of_nonneg_right hsum s.card_pos.le) ?_
    rw [mul_div_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (live_average (i:=M+t) s h a b) (sq_nonneg _)) ?_
    have hM : 0 < shifted d (M+t) := by
      have := s.degree
      unfold shifted
      positivity
    rw [← mul_assoc,← mul_pow,div_mul_div_cancel₀ hM.ne']
    exact le_rfl

end LateClique
