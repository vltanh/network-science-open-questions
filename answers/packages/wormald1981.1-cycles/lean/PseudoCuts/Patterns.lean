module

public import PseudoCuts.Envelope

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PseudoCuts

variable {V : Type} [Fintype V] {G H : Graph V} {d : V → ℕ} {U A : Finset V} {R k : ℕ}

def shapes (A : Finset V) : ℕ → Finset (Graph V)
  | 0 => {0}
  | h + 1 => (A ×ˢ A).biUnion fun p ↦ (shapes A h).image fun G ↦ G + edge p.1 p.2

theorem scaled_union {α β : Type} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    {a c : ℕ} (h : ∀ i ∈ s, a * #(t i) ≤ c) :
    a * #(s.biUnion t) ≤ #s * c := by
  refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
  rw [mul_sum]
  exact sum_upper _ h

theorem shapes_card (A : Finset V) (t : ℕ) : #(shapes A t) ≤ (#A ^ 2) ^ t := by
  induction t with
  | zero => simp [shapes]
  | succ t ih =>
    rw [shapes, pow_succ', sq, ← card_product]
    rw [sq, ← card_product] at ih
    exact card_biUnion_le.trans (sum_upper _ fun _ _ ↦ card_image_le.trans ih)

theorem total_add (G H : Graph V) :
    total (degree (G + H)) = total (degree G) + total (degree H) := by
  simp only [degree_add, total, Pi.add_apply, sum_add_distrib]

theorem shapes_extract (h : Valid G) (hA : ∀ i j, 0 < G i j → i ∈ A ∧ j ∈ A)
    (t : ℕ) (ht : 2 * t ≤ total (degree G)) :
    ∃ H ∈ shapes A t, H ≤ G ∧ total (degree H) = 2 * t := by
  induction t generalizing G with
  | zero =>
    exact ⟨0, by simp [shapes], fun _ _ ↦ Nat.zero_le _, by simp [total, degree]⟩
  | succ t ih =>
    obtain ⟨i, hi⟩ := exists_positive (f := degree G) (by omega)
    obtain ⟨j, hj⟩ := exists_positive (f := G i) hi
    have hm := edge_le h hj
    have he := total_decrement (degree_mono hm)
    rw [← degree_sub hm] at he
    obtain ⟨H, hs, le, ht'⟩ := ih (h.sub (valid_edge i j))
      (fun x y hp ↦ hA x y (hp.trans_le (Nat.sub_le _ _))) (by omega)
    refine ⟨H + edge i j, ?_, ?_, ?_⟩
    · rw [shapes]
      exact mem_biUnion.mpr ⟨(i,j), mem_product.mpr (hA _ _ hj),
        mem_image.mpr ⟨H, hs, rfl⟩⟩
    · exact (add_le_add_left le _).trans_eq (tsub_add_cancel_of_le hm)
    · rw [total_add, ht', show total (degree (edge i j)) = 2 from sum_degree_edge _ _]
      omega

theorem shape_exact (h : Valid G) {t : ℕ} (ht : total (degree G) = 2 * t) :
    G ∈ shapes univ t := by
  obtain ⟨H, hm, hl, he⟩ := shapes_extract h
    (fun i j _ ↦ ⟨mem_univ i, mem_univ j⟩) t ht.ge
  have p : degree H = degree G := funext fun i ↦
    (sum_eq_sum_iff_of_le (fun i _ ↦ degree_mono hl i)).mp
      (he.trans ht.symm) i (mem_univ i)
  have q : H = G := funext fun i ↦ funext fun j ↦
    (sum_eq_sum_iff_of_le (fun j _ ↦ hl i j)).mp (congrFun p i) j (mem_univ j)
  rwa [← q]

def inside (G : Graph V) (A : Finset V) : Graph V :=
  fun i j ↦ if i ∈ A ∧ j ∈ A then G i j else 0

omit [Fintype V] in
theorem inside_valid (h : Valid G) (A : Finset V) : Valid (inside G A) := by
  constructor
  · intro i j
    simp only [inside, h.1 i j, and_comm]
  · intro i
    unfold inside
    split
    · exact h.2 _
    · exact Even.zero

theorem inside_deg (G : Graph V) (A : Finset V) (i : V) :
    degree (inside G A) i = if i ∈ A then ∑ j ∈ A, G i j else 0 := by
  by_cases h : i ∈ A
  · simp [degree, inside, h]
  · simp [degree, inside, h]

theorem inside_total (G : Graph V) (A : Finset V) :
    total (degree (inside G A)) = internal G A := by
  simp [total, inside_deg, internal]

theorem shape_excess (h : Valid G) (a : 2 * #A < internal G A) :
    ∃ H ∈ shapes A (#A + 1), H ≤ G := by
  have he := total_even (inside_valid h A)
  obtain ⟨r, hr⟩ := he
  have p : 2 * (#A + 1) ≤ total (degree (inside G A)) := by
    rw [← inside_total] at a
    omega
  obtain ⟨H, hm, hl, _⟩ := shapes_extract (A := A) (inside_valid h A)
    (by intro i j hp; unfold inside at hp; split at hp <;> simp_all) _ p
  refine ⟨H, hm, hl.trans ?_⟩
  intro i j
  unfold inside
  split <;> simp

theorem fixed_pattern (hd : ∀ i, d i ≤ R) {t n : ℕ} (hn : n + 2 * t ≤ total d)
    (hp : H ∈ shapes A t) :
    n ^ t * #((graphs d).filter fun G ↦ H ≤ G) ≤ (R ^ 3 + 2) ^ t * #(graphs d) := by
  induction t generalizing H d with
  | zero => simpa using (card_filter_le (graphs d) fun G ↦ H ≤ G)
  | succ t ih =>
    rw [shapes] at hp
    obtain ⟨⟨i, j⟩, _, q⟩ := mem_biUnion.mp hp
    obtain ⟨P, hm, rfl⟩ := mem_image.mp q
    by_cases he : degree (edge i j) ≤ d
    · let r := d - degree (edge i j)
      have e : #((graphs d).filter fun G ↦ P + edge i j ≤ G) =
          #((graphs r).filter fun G ↦ P ≤ G) := by
        unfold r
        rw [← residual (valid_edge _ _) he (fun G ↦ P ≤ G)]
        congr 1
        refine filter_congr fun G _ ↦ ⟨fun le ↦ ?_, fun ⟨le, lt⟩ ↦ ?_⟩
        · exact ⟨fun x y ↦ (Nat.le_add_left _ _).trans (le x y),
            fun x y ↦ Nat.le_sub_of_add_le (le x y)⟩
        · exact (add_le_add_left lt _).trans_eq (tsub_add_cancel_of_le le)
      have ht := total_decrement he
      have a := ih (d := r) (fun x ↦ (Nat.sub_le _ _).trans (hd x)) (by unfold r; omega) hm
      have b : n * #(graphs r) ≤ (R ^ 3 + 2) * #(graphs d) := by
        have hs : total d * freq d i j ≤ (R ^ 3 + 2) * #(graphs d) := switch hd i j
        rw [freq_eq he] at hs
        exact (Nat.mul_le_mul_right _ (show n ≤ total d by omega)).trans hs
      rw [e, pow_succ, pow_succ]
      calc
        _ = n * (n ^ t * #((graphs r).filter fun G ↦ P ≤ G)) := by ring
        _ ≤ n * ((R ^ 3 + 2) ^ t * #(graphs r)) := Nat.mul_le_mul_left _ a
        _ = (R ^ 3 + 2) ^ t * (n * #(graphs r)) := by ring
        _ ≤ _ := (Nat.mul_le_mul_left _ b).trans_eq (by ring)
    · have z : ((graphs d).filter fun G ↦ P + edge i j ≤ G) = ∅ := by
        refine filter_eq_empty_iff.mpr fun G hg le ↦ he ?_
        rw [← (mem_graphs.mp hg).2]
        exact degree_mono (fun i j ↦ (Nat.le_add_left _ _).trans (le i j))
      simp [z]

end PseudoCuts
