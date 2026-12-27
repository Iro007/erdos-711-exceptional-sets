module

public import Erdos711.Rows

@[expose] public section

/-!
# Counting simultaneous prime hits on translated intervals

We only need the spacing implication of the Chinese remainder theorem.
No distribution hypothesis about the starting point is used.
-/

open Finset
namespace Erdos711

lemma prime_product_dvd {s : Finset ℕ} {x : ℕ}
    (h : ∀ p ∈ s, p.Prime ∧ p ∣ x) : (∏ p ∈ s, p) ∣ x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [prod_insert hps]
    obtain ⟨hp, hd⟩ := h p (mem_insert_self _ _)
    have hs : ∀ q ∈ s, q.Prime ∧ q ∣ x := fun q hq => h q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ s, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp (hs q hq).1).mpr (by rintro rfl; contradiction)
    exact hc.mul_dvd_of_dvd_of_dvd hd (ih hs)

/-- Each pinned prime has a fixed position in the quotient interval. -/
private def Pinned (d : ℕ) (s X : Finset ℕ) : Prop :=
  ∀ p ∈ s, p.Prime ∧ ∃ j, ∀ m ∈ X, p ∣ m / d + j

variable {M T n L d k : ℕ} {s X : Finset ℕ}

private lemma gap_dvd (h : Pinned d s X) {a b : ℕ} (ha : a ∈ X) (hb : b ∈ X)
    (heq : a % d = b % d) : d * (∏ p ∈ s, p) ∣ a - b := by
  have hd : (∏ p ∈ s, p) ∣ a / d - b / d := by
    apply prime_product_dvd
    intro p hp
    obtain ⟨hp', j, hj⟩ := h p hp
    exact ⟨hp', by simpa [Nat.add_sub_add_right] using Nat.dvd_sub (hj a ha) (hj b hb)⟩
  have hh : d * (a/d - b/d) = a - b := by
    rw [Nat.mul_sub_left_distrib]
    have := Nat.div_add_mod a d
    have := Nat.div_add_mod b d
    omega
  exact hh ▸ Nat.mul_dvd_mul_left d hd

private lemma pinned_count (hd : 0 < d) (hx : X ⊆ Ico M (M+T)) (h : Pinned d s X) :
    #X * (∏ p ∈ s, p) ≤ T + d * (∏ p ∈ s, p) := by
  let P := ∏ p ∈ s, p
  have hp : 0 < P := prod_pos fun p hp => (h p hp).1.pos
  have hw := Nat.mul_pos hd hp
  have step {a b : ℕ} (ha : a ∈ X) (hb : b ∈ X)
      (heq : (a-M) / (d*P) = (b-M) / (d*P)) (hr : a % d = b % d) : a ≤ b := by
    have hma := (mem_Ico.mp (hx ha)).1
    have hmb := (mem_Ico.mp (hx hb)).1
    have hdvd : d * P ∣ a - M - (b - M) := by
      rw [show a - M - (b - M) = a - b by omega]
      exact gap_dvd h ha hb hr
    have := le_of_chunk hw heq hdvd
    omega
  have hc : #X ≤ #(range (T / (d * P) + 1) ×ˢ range d) := by
    apply card_le_card_of_injOn fun a => ((a-M) / (d*P), a % d)
    · intro a ha
      have hm := mem_Ico.mp (hx ha)
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (show a-M ≤ T by omega))), mem_range.mpr (Nat.mod_lt _ hd)⟩
    · intro a ha b hb heq
      obtain ⟨hq, hr⟩ := Prod.mk.inj heq
      exact le_antisymm (step ha hb hq hr) (step hb ha hq.symm hr.symm)
  rw [card_product, card_range, card_range] at hc
  calc
    _ ≤ (T / (d*P) + 1) * d * P := Nat.mul_le_mul_right P hc
    _ = T / (d*P) * (d*P) + d*P := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.div_mul_le_self T _) _

private def available (n : ℕ) (s : Finset ℕ) : Finset ℕ :=
  ((Icc 1 n).filter Nat.Prime) \ s

private def restrictHits (X : Finset ℕ) (d j p : ℕ) :=
  X.filter fun m => p ∣ m / d + j

private lemma count_choices (n L d : ℕ) (s X : Finset ℕ) :
    ∑ m ∈ X, (#(hits n L (m/d) \ s) : ℝ) ≤
      ∑ j ∈ Icc 1 L, ∑ p ∈ available n s, (#(restrictHits X d j p) : ℝ) := by
  let fibre (m j : ℕ) := (available n s).filter fun p => p ∣ m/d+j
  have sub (m : ℕ) : hits n L (m/d) \ s ⊆ (Icc 1 L).biUnion (fibre m) := by
    intro p hp
    obtain ⟨hh, hs⟩ := mem_sdiff.mp hp
    obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hh
    obtain ⟨hI, hpr, _, hdiv⟩ := mem_largePrimes.mp hpj
    exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr hI, hpr⟩, hs⟩, hdiv⟩⟩
  calc
    _ ≤ ∑ m ∈ X, ∑ j ∈ Icc 1 L, (#(fibre m j) : ℝ) := by
      refine sum_le_sum fun m _ => ?_
      exact_mod_cast (card_le_card (sub m)).trans card_biUnion_le
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      simp only [fibre, restrictHits, ← sum_boole]
      rw [sum_comm]

/-- Count ordered choices one prime at a time. The set s records primes
already used, so its product can be charged in the spacing estimate. -/
private lemma joint_count (hd : 0 < d) (hdn : d ≤ n) {R : ℝ} (hr : 0 < R)
    (hx : X ⊆ Ico M (M+T)) (hs : s ⊆ Icc 1 n) (hpin : Pinned d s X)
    (hsize : ∀ m ∈ X, R + #s + (k : ℝ) ≤ #(hits n L (m/d))) :
    (#X : ℝ) * (∏ p ∈ s, (p : ℝ)) * R^k ≤
      (T + (n : ℝ)^(#s+k+1)) * (L * (harmonic n : ℝ))^k := by
  induction k generalizing s X with
  | zero =>
    simp only [pow_zero, mul_one, add_zero]
    have hP : (∏ p ∈ s, p) ≤ n ^ #s :=
      prod_le_pow_card s id n (fun p hp => (mem_Icc.mp (hs hp)).2)
    have hB : d * (∏ p ∈ s, p) ≤ n ^ (#s+1) :=
      (Nat.mul_le_mul hdn hP).trans_eq (pow_succ' _ _).symm
    rw [← Nat.cast_prod]
    exact_mod_cast (pinned_count hd hx hpin).trans (Nat.add_le_add_left hB T)
  | succ k ih =>
    let P := ∏ p ∈ s, (p : ℝ)
    let V := (T + (n : ℝ)^(#s+(k+1)+1)) * (L * (harmonic n : ℝ))^k
    have hP : 0 ≤ P := by unfold P; positivity
    have hH : 0 ≤ (harmonic n : ℝ) := by rw [← mass_Icc]; exact mass_nonneg _
    have hV : 0 ≤ V := by unfold V; positivity
    have per_prime (j : ℕ) (p : ℕ) (hp : p ∈ available n s) :
        (#(restrictHits X d j p) : ℝ) * (P * R^k) ≤ V * (p : ℝ)⁻¹ := by
      obtain ⟨hpI, hps⟩ := mem_sdiff.mp hp
      obtain ⟨hpn, hprime⟩ := mem_filter.mp hpI
      have hpp : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
      let Y := restrictHits X d j p
      have hy : Y ⊆ X := filter_subset _ _
      have hpinned : Pinned d (insert p s) Y := by
        intro a ha
        rcases mem_insert.mp ha with rfl | has
        · exact ⟨hprime, j, fun m hm => (mem_filter.mp hm).2⟩
        · obtain ⟨ha', b, hb⟩ := hpin a has
          exact ⟨ha', b, fun m hm => hb m (hy hm)⟩
      have hsize' : ∀ m ∈ Y, R + #(insert p s) + (k : ℝ) ≤ #(hits n L (m/d)) := by
        intro m hm
        rw [card_insert_of_notMem hps, Nat.cast_add, Nat.cast_one]
        have h₁ := hsize m (hy hm)
        rw [Nat.cast_succ] at h₁
        linarith
      have hc := ih (hy.trans hx) (insert_subset hpn hs) hpinned hsize'
      rw [prod_insert hps, card_insert_of_notMem hps, show #s+1+k = #s+(k+1) by omega] at hc
      rw [← div_eq_mul_inv, le_div_iff₀ hpp]
      change (#Y : ℝ) * (P * R^k) * p ≤ V
      convert hc using 1
      unfold P
      ring
    have lower : (#X : ℝ) * R ≤
        ∑ j ∈ Icc 1 L, ∑ p ∈ available n s, (#(restrictHits X d j p) : ℝ) := by
      refine le_trans ?_ (count_choices n L d s X)
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro m hm
      have h₁ : (#(hits n L (m/d)) : ℝ) ≤ #(hits n L (m/d) \ s) + (#s : ℝ) := by
        exact_mod_cast card_le_card_sdiff_add_card
      linarith [hsize m hm, Nat.cast_nonneg (α := ℝ) (k+1)]
    calc
      _ = (#X : ℝ) * R * (P * R^k) := by unfold P; ring
      _ ≤ (∑ j ∈ Icc 1 L, ∑ p ∈ available n s,
              (#(restrictHits X d j p) : ℝ)) * (P * R^k) :=
        mul_le_mul_of_nonneg_right lower (by positivity)
      _ ≤ ∑ _ ∈ Icc 1 L, V * (harmonic n : ℝ) := by
        rw [sum_mul]
        apply sum_le_sum
        intro j _
        rw [sum_mul]
        refine (sum_le_sum (per_prime j)).trans ?_
        rw [← mul_sum, ← mass_Icc]
        apply mul_le_mul_of_nonneg_left _ hV
        exact mass_mono (fun _ hp => (mem_filter.mp (mem_sdiff.mp hp).1).1)
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, pow_succ]
        unfold V
        ring

/-- A uniform finite upper tail estimate for every translated block of starts. -/
theorem count_hits {B : ℝ} (hB : 0 < B) (hL : 0 < L) (hd : 0 < d) (hdn : d ≤ n)
    (hk : 8 * (k : ℝ) ≤ L * B) (hx : X ⊆ Ico M (M+T))
    (hsize : ∀ m ∈ X, L * B / 4 < (#(hits n L (m/d)) : ℝ)) :
    (#X : ℝ) ≤ (T + (n : ℝ)^(k+1)) * (8 * (harmonic n : ℝ) / B)^k := by
  let R := L * B / 8
  have hr : 0 < R := by unfold R; positivity
  have hsize' : ∀ m ∈ X, R + (#(∅ : Finset ℕ) : ℝ) + k ≤ #(hits n L (m/d)) := by
    intro m hm
    simp only [card_empty, Nat.cast_zero, add_zero]
    unfold R
    linarith [hsize m hm]
  have hc := joint_count hd hdn hr hx (empty_subset _) (by simp [Pinned]) hsize'
  simp only [prod_empty, mul_one, card_empty, zero_add] at hc
  have heq : 8 * (harmonic n : ℝ) / B = L * (harmonic n : ℝ) / R := by
    unfold R
    field_simp
  rw [heq, div_pow, ← mul_div_assoc]
  exact (le_div_iff₀ (pow_pos hr _)).mpr hc

open scoped Classical in
/-- Count failures for the strict endpoint convention. -/
noncomputable def failures (n L M T : ℕ) : Finset ℕ :=
  (Ico M (M+T)).filter fun m => ¬ HasDivisibleDistinctTuple n m (n*L+1)

/-- Explicit exceptional-set bound, with no assumption on the block origin M. -/
theorem finite_tail {A B D : ℝ} {t : ℕ} (h : Admissible n L t A B D)
    (hk : 8 * (k : ℝ) ≤ L * B) (M T : ℕ) :
    (#(failures n L M T) : ℝ) ≤
      n * ((T + (n : ℝ)^(k+1)) * (8 * (harmonic n : ℝ) / B)^k) := by
  classical
  let X (d : ℕ) := (Ico M (M+T)).filter fun m =>
    L * B / 4 < (#(hits n L (m/d)) : ℝ)
  have hs : failures n L M T ⊆ (Icc 1 n).biUnion X := by
    intro m hm
    obtain ⟨hmI, hf⟩ := mem_filter.mp hm
    obtain ⟨d, hd, he⟩ := row_certificate h hf
    exact mem_biUnion.mpr ⟨d, hd, mem_filter.mpr ⟨hmI, he⟩⟩
  calc
    _ ≤ ∑ d ∈ Icc 1 n, (#(X d) : ℝ) := by
      exact_mod_cast (card_le_card hs).trans card_biUnion_le
    _ ≤ ∑ _ ∈ Icc 1 n, (T + (n : ℝ)^(k+1)) * (8 * (harmonic n : ℝ) / B)^k := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd1, hdn⟩ := mem_Icc.mp hd
      exact count_hits h.large h.length hd1 hdn hk (filter_subset _ _)
        (fun _ hm => (mem_filter.mp hm).2)
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

end Erdos711
