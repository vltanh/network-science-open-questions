module

public import SeparableParts.Spacing
public import SeparableParts.Results

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts



open Graph

variable {s : Multiset ℕ} {xs : List ℕ} {R m D : ℕ}

theorem spread_degrees (R : ℕ) (hn : 4 ≤ s.card) (he : 2 ∣ s.card) :
    ∃ m D, Degrees (spread s R) m D ∧ D + (spread s R).card ≤ m := by
  have hc : (spread s R).card = s.card := card_map ..
  have hp : Positive (spread s R) := by
    intro z hz
    have := (spread_bounds hz).1
    have := base_large s R
    omega
  have hs : 2 ∣ (spread s R).sum := by
    rw [spread,raise_sum]
    exact Nat.dvd_add (dvd_mul_of_dvd_left he _) (dvd_mul_of_dvd_left
      (by unfold scale; exact dvd_mul_right 2 _) _)
  obtain ⟨m,hm⟩ := hs
  obtain ⟨D,t,ht,hmax⟩ := take_max (s:=spread s R) (by omega)
  have hd : D ∈ spread s R := by rw [ht]; simp
  have hu : ∀ z ∈ spread s R, z ≤ D := by
    rw [ht]
    simpa using hmax
  have hl := card_mul_le (s:=spread s R) (x:=base s R) (fun z hz => (spread_bounds hz).1)
  have := Nat.mul_le_mul_right (base s R) hn
  have := (spread_bounds hd).2
  have := base_large s R
  rw [hm,hc] at hl
  exact ⟨m,D,⟨by omega,hp,hm,hd,hu,by omega⟩,by omega⟩

theorem spread_gcd (R : ℕ) (hn : 2 ≤ s.card) (hu : s.Nodup) :
    (spread s R).gcd = 1 := by
  have hc : 2 ≤ (spread s R).card := by simpa [spread] using hn
  obtain ⟨x,y,t,he,_,_⟩ := ordered hc
  have hx : x ∈ spread s R := by simp [he]
  have hy : y ∈ spread s R := by simp [he]
  have hd := spread_nodup (R:=R) hu
  rw [he,nodup_cons,mem_cons] at hd
  have hxy := spread_coprime hx hy (fun he => hd.1 (.inl he))
  have hf := Nat.dvd_gcd (Multiset.gcd_dvd hx) (Multiset.gcd_dvd hy)
  rw [Nat.coprime_iff_gcd_eq_one.mp hxy] at hf
  exact Nat.dvd_one.mp hf

theorem nodup_clear (h : s.Nodup) : ¬Blocked s := by
  rintro ⟨a,p,i,j,_,_,hi,hj,rfl⟩
  have hc := nodup_iff_count_le_one.mp h a
  rw [count_cons,count_cons,count_replicate_self] at hc
  omega

theorem spread_low (hs : s.Nodup) (h : Degrees (spread s R) m D)
    (hd : D + (spread s R).card ≤ m) {b : ℕ} (hl : 1 ≤ b)
    (hu : b+2 ≤ (spread s R).card) : Parts b 1 (spread s R) := by
  have he := h.total
  have hh : ∀ z ∈ spread s R, 4 ≤ z := by
    intro z hz
    have := (spread_bounds hz).1
    have := base_large s R
    omega
  rcases hu.eq_or_lt with hr | hr
  · rw [show b = (spread s R).card-2 by omega,connected_near_iff h,
      spread_gcd R (by simpa [spread] using h.order) hs,Nat.div_one]
    exact ⟨by omega,by omega,by omega,nodup_clear (spread_nodup hs)⟩
  have hw : Window (spread s R) b := by
    refine ⟨h.positive,h.even,by omega,by omega,?_,?_⟩
    · rw [leaves_absent (fun z hz => le_trans (by decide) (hh z hz))]
      omega
    intro z hz
    have := h.dominates z hz
    omega
  apply eligible_parts
  apply hw.large _ ⟨D,h.top,hh D h.top⟩ (mixed h.top _)
  · rw [high_eq (fun z hz => le_trans (by decide) (hh z hz))]
    omega
  have := spread_odd h.top
  omega

/-- The value of a distinct degree serves as its own vertex label. -/
theorem partition_reduction (xs : List ℕ) (R : ℕ)
    (hk : 2 ≤ xs.length) (hp : ∀ x ∈ xs, 0 < x) :
    let s := encoding xs R
    s.card = 2*xs.length ∧ s.Nodup ∧
    (∀ x ∈ s, x%2=1) ∧
    (∀ x ∈ s, ∀ y ∈ s, R*x ≤ (R+1)*y ∧ (x ≠ y → x.Coprime y)) ∧
    (∀ b, 1 ≤ b → b+2 ≤ s.card → ConnectedCount s.toFinset id b) ∧
    (Achievable s.toFinset id (s.card-1) ↔ Balanced (xs : Multiset ℕ)) ∧
    (ConnectedCount s.toFinset id (s.card-1) ↔ Balanced (xs : Multiset ℕ)) := by
  let t := tags (xs.sum+1) xs
  let s := spread t R
  have ht : t.card = 2*xs.length := tag_card xs
  have hn : 4 ≤ t.card := by omega
  have hu : t.Nodup := tags_nodup (by omega) hp
  have hc : s.card = 2*xs.length := (card_map ..).trans ht
  have hs : s.Nodup := spread_nodup hu
  have he : seq s.toFinset id = s := by
    rw [seq,toFinset_val,dedup_eq_self.mpr hs,map_id]
  have ho : s.toFinset.card = s.card := by rw [← seq_card _ id,he]
  obtain ⟨m,D,hd,hr⟩ := spread_degrees R hn (by omega)
  have hg : Degrees (seq s.toFinset id) m D := by rwa [he]
  have ha : AtRank s ↔ Balanced (xs : Multiset ℕ) := by
    have hh : 2*s.card-2 ≤ s.sum/s.gcd := by
      have ht' := hd.total
      change 2*(spread t R).card-2 ≤ (spread t R).sum/(spread t R).gcd
      rw [spread_gcd R (by omega) hu,Nat.div_one]
      omega
    rw [AtRank,and_iff_left hh]
    have := base_large t R
    exact tags_balance (by omega) (scale_pos t) (show scale t * t.sum < base t R by omega)
  have htree := graph_tree hg
  rw [ho,he,ha] at htree
  refine ⟨hc,hs,fun _ hx => spread_odd hx,fun _ hx _ hy =>
    ⟨spread_ratio hx hy,spread_coprime hx hy⟩,?_,htree⟩
  intro b h1 h2
  change ConnectedCount s.toFinset id b
  rw [graph_connected_iff hg,he]
  exact spread_low hu hd hr h1 h2

end SeparableParts
