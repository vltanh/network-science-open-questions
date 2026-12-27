module

public import SeparableParts.Exchange

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s : Multiset ℕ} {x D a p i j : ℕ}

theorem raise_hub (ha : 0 < a) (hp : 0 < p) (hi : 0 < i) (hj : 0 < j)
    (h : a < D) (he : D-a = p+i*a)
    (hs : s = (p+j*a) ::ₘ replicate (i+j) a) :
    Blocked (a ::ₘ D ::ₘ s) := by
  have hD : D = p+(i+1)*a := by nlinarith [Nat.sub_add_cancel h.le]
  refine ⟨a,p,i+1,j,ha,hp,by omega,hj,?_⟩
  rw [hs, hD, show i+1+j = i+j+1 by omega,replicate_succ]
  simp only [cons_swap]

theorem narrow_hubs (ha : 0 < a) (hp : 0 < p) (hi : 0 < i) (hj : 0 < j)
    (h : a < D)
    (he : (D-a) ::ₘ s = (p+i*a) ::ₘ (p+j*a) ::ₘ replicate (i+j) a)
    (ho : ∀ z ∈ s, a ≤ z ∧ z ≤ D) (hb : ¬Blocked (a ::ₘ D ::ₘ s)) :
    D = 2*a ∧ s = (p+a) ::ₘ (p+a) ::ₘ a ::ₘ 0 := by
  have hm : D-a ∈ (p+i*a) ::ₘ (p+j*a) ::ₘ replicate (i+j) a := by rw [← he]; simp
  simp only [mem_cons, mem_replicate] at hm
  rcases hm with ht | ht | ⟨_,ht⟩
  · rw [ht] at he
    exact (hb (raise_hub ha hp hi hj h ht ((cons_inj_right _).mp he))).elim
  · rw [ht,cons_swap (p+i*a),Nat.add_comm i j] at he
    exact (hb (raise_hub ha hp hj hi h ht ((cons_inj_right _).mp he))).elim
  have hd : D = 2*a := by omega
  have hmax : ∀ z ∈ (p+i*a) ::ₘ (p+j*a) ::ₘ replicate (i+j) a, z ≤ 2*a := by
    rw [← he]
    intro z hz
    rcases mem_cons.mp hz with rfl | hz
    · omega
    exact (ho _ hz).2.trans_eq hd
  have hi' : i = 1 := by
    have := hmax (p+i*a) (by simp)
    by_contra! h'
    linarith [Nat.mul_le_mul_right a (show 2 ≤ i by omega)]
  have hj' : j = 1 := by
    have := hmax (p+j*a) (by simp)
    by_contra! h'
    linarith [Nat.mul_le_mul_right a (show 2 ≤ j by omega)]
  subst i j
  rw [ht,one_mul,replicate_succ,replicate_succ,replicate_zero,
      cons_swap (p+a) a, cons_swap (p+a) a] at he
  exact ⟨hd,(cons_inj_right _).mp he⟩

theorem tight_exchange (ha : 0 < a) (hp : 0 < p) (hpa : p ≤ a)
    (hr : Budget (a ::ₘ (2*a) ::ₘ (p+a) ::ₘ (p+a) ::ₘ a ::ₘ 0)) :
    Test ((p+a-a) ::ₘ (2*a) ::ₘ (p+a) ::ₘ a ::ₘ 0) := by
  have hl : p < a := by
    by_contra! h
    obtain rfl := le_antisymm hpa h
    specialize hr p hp (by simp [Divides,two_mul])
    simp [Room] at hr
    omega
  apply Triangle.necessary
  apply four_unique
  · simp
  · simp
    omega
  · simp
    omega
  · simp [Strict]
    omega

theorem hub_slack (hp : 0 < p) (hi : 0 < i) (hj : 0 < j)
    (hxa : x < a)
    (he : (D-x) ::ₘ s = (p+i*a) ::ₘ (p+j*a) ::ₘ replicate (i+j) a) :
    2*D < ((D-x) ::ₘ s).sum := by
  have hm : D-x ∈ (p+i*a) ::ₘ (p+j*a) ::ₘ replicate (i+j) a := by rw [← he]; simp
  rw [he]
  simp only [mem_cons, mem_replicate] at hm
  simp
  have hu := larger_hub a hp hi
  have hv := larger_hub a hp hj
  have hl : D ≤ (D-x)+x := by omega
  rcases hm with hm | hm | ⟨_,hm⟩
  · linarith [Nat.mul_le_mul_right a hj]
  · linarith [Nat.mul_le_mul_right a hi]
  linarith [Nat.mul_le_mul_right a hi,Nat.mul_le_mul_right a hj]

theorem swap_small (hn : 2 ≤ s.card) (hx : 0 < x) (hy : x < a) (hD : a ≤ D)
    (ho : ∀ z ∈ s, a ≤ z ∧ z ≤ D)
    (hr : 2*D < ((D-x) ::ₘ a ::ₘ s).sum)
    (h2 : 2 ∣ (x ::ₘ D ::ₘ a ::ₘ s).sum)
    (hb : Budget (x ::ₘ D ::ₘ a ::ₘ s))
    (hm : 3 ≤ s.card → a ∈ s) :
    Test ((a-x) ::ₘ D ::ₘ s) := by
  by_cases h : s.card = 2
  · apply Triangle.necessary
    apply four_unique (by simp [h]) (unique_exchange hx hy hD (fun z hz => (ho z hz).1))
      (alternate_even hy h2)
    exact alternate_strict hy hD
      (fun z hz => ⟨hy.le.trans (ho z hz).1,(ho z hz).2⟩) hx hr
  apply alternate_test hn hx hy hD ho hr h2
  intro g hg hd
  have hd' := divides_cons.mp hd
  have hga := (divides_cons.mp hd'.2).2 a (hm (by omega))
  rw [cons_swap D] at hb
  apply room_of_divides hg hx hy _ hb hd ((Nat.dvd_sub_iff_right hy.le hga).mp hd'.1)
  intro z hz
  rcases mem_cons.mp hz with rfl | hz
  · omega
  exact hy.le.trans (ho z hz).1

theorem blocked_exchange (h : x < D) (hx : 0 < x)
    (ho : ∀ z ∈ s, x ≤ z ∧ z ≤ D) (hr : Budget (x ::ₘ D ::ₘ s))
    (hb : ¬Blocked (x ::ₘ D ::ₘ s)) (hf : Blocked ((D-x) ::ₘ s))
    (h2 : 2 ∣ (x ::ₘ D ::ₘ s).sum) :
    ∃ y t, s = y ::ₘ t ∧ x < y ∧ Test ((y-x) ::ₘ D ::ₘ t) := by
  obtain ⟨a,p,i,j,ha,hp,hi,hj,he⟩ := hf
  have hcount := congrArg (Multiset.count a) he
  simp only [count_cons, count_replicate_self] at hcount
  have hc : (if a = D-x then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
  have has : a ∈ s := count_pos.mp (by omega)
  rcases (ho a has).1.eq_or_lt with rfl | hxa
  · obtain ⟨rfl,rfl⟩ := narrow_hubs ha hp hi hj h he ho hb
    refine ⟨p+x,_,rfl,by omega,tight_exchange ha hp ?_ hr⟩
    have := (ho (p+x) (mem_cons_self ..)).2
    omega
  obtain ⟨t,rfl⟩ := exists_cons_of_mem has
  have hcard := congrArg card he
  simp at hcard
  rw [count_cons_self] at hcount
  have hl : ∀ z ∈ t, a ≤ z ∧ z ≤ D := by
    intro z hz
    refine ⟨?_, (ho z (mem_cons_of_mem hz)).2⟩
    have hm : z ∈ (p+i*a) ::ₘ (p+j*a) ::ₘ replicate (i+j) a := by
      rw [← he]
      simp [hz]
    simp only [mem_cons, mem_replicate] at hm
    have := larger_hub a hp hi
    have := larger_hub a hp hj
    omega
  refine ⟨a,t,rfl,hxa,swap_small (by omega) hx hxa (ho a has).2 hl
      (hub_slack hp hi hj hxa he) h2 hr ?_⟩
  intro hk
  exact count_pos.mp (by omega)

end SeparableParts
