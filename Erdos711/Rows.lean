module

public import Erdos711.Divisors
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

/-!
# The row certificate
A failed matching implies that the prime divisors above L of one
length-L quotient interval have large union.
-/

open Finset
namespace Erdos711

/-- Same natural-number domain and strict endpoints as Formal Conjectures #711. -/
def HasDivisibleDistinctTuple (n m H : ℕ) : Prop :=
  ∃ a : Fin n → ℕ, Function.Injective a ∧
    ∀ i : Fin n, m < a i ∧ a i < m + H ∧ (i.val + 1) ∣ a i

/-- Numerical hypotheses for an interval containing nL integers.
The peeling depth in the divisor estimate is t+1. -/
structure Admissible (n L t : ℕ) (A B D : ℝ) : Prop where
  length : 0 < L
  small : 0 < A
  large : 0 < B
  budget : 16 * ((harmonic L : ℝ) + harmonic n) ≤ A
  divisors : ∀ d, 1 ≤ d → d ≤ n → (#d.divisors : ℝ) ≤ D
  capacity : D * (A * (1 + A ^ 2 + B) ^ t + n * ((A ^ 2 + A) / L) ^ (t+1)) ≤ L / (2 : ℝ)

/-- Prime hits in the interval of quotients (z,z+L]. -/
def hits (n L z : ℕ) : Finset ℕ :=
  (Icc 1 L).biUnion fun j => largePrimes n L (z + j)

lemma le_of_chunk {i j e : ℕ} (he : 0 < e) (heq : i / e = j / e) (hd : e ∣ i - j) :
    i ≤ j := by
  by_contra! h
  have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd
  have h₂ := Nat.lt_div_mul_add (a := i) he
  rw [heq] at h₂
  have h₃ := Nat.div_mul_le_self j e
  omega

private lemma count_multiples (z L e : ℕ) (he : 0 < e) :
    #((Icc 1 L).filter fun j => e ∣ z + j) ≤ L / e + 1 := by
  apply le_trans _ (card_range (L / e + 1)).le
  apply card_le_card_of_injOn (· / e)
  · intro j hj
    have h := (mem_Icc.mp (mem_filter.mp hj).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h))
  · intro i hi j hj h
    obtain hi' := (mem_filter.mp hi).2
    obtain hj' := (mem_filter.mp hj).2
    exact le_antisymm (le_of_chunk he h (by simpa [Nat.add_sub_add_left] using Nat.dvd_sub hi' hj'))
      (le_of_chunk he h.symm (by simpa [Nat.add_sub_add_left] using Nat.dvd_sub hj' hi'))

private lemma small_average (z L : ℕ) :
    ∑ j ∈ Icc 1 L, (#(divisorsTo L (z+j)) : ℝ) ≤ 2 * L * (harmonic L : ℝ) := by
  simp only [divisorsTo, ← sum_boole]
  rw [sum_comm, ← mass_Icc, mass, mul_sum]
  apply sum_le_sum
  intro e he
  obtain ⟨he1, hel⟩ := mem_Icc.mp he
  rw [sum_boole]
  have he' : (0 : ℝ) < e := by exact_mod_cast he1
  calc
    _ ≤ ((L / e : ℕ) : ℝ) + 1 := by exact_mod_cast count_multiples z L e he1
    _ ≤ (L : ℝ) / e + L / e := add_le_add Nat.cast_div_le
      ((one_le_div he').mpr (by exact_mod_cast hel))
    _ = _ := by ring

private lemma prime_disjoint (n L z : ℕ) :
    (↑(Icc 1 L) : Set ℕ).PairwiseDisjoint (fun j => largePrimes n L (z+j)) := by
  rw [pairwiseDisjoint_iff]
  intro i hi j hj h
  obtain ⟨p, hp⟩ := h
  obtain ⟨hpi, hpj⟩ := mem_inter.mp hp
  obtain ⟨_, _, hlp, hipe⟩ := mem_largePrimes.mp hpi
  have hjpe := (mem_largePrimes.mp hpj).2.2.2
  have hq : i / p = j / p := by
    rw [Nat.div_eq_of_lt ((mem_Icc.mp hi).2.trans_lt hlp),
      Nat.div_eq_of_lt ((mem_Icc.mp hj).2.trans_lt hlp)]
  exact le_antisymm (le_of_chunk (by omega) hq
    (by simpa [Nat.add_sub_add_left] using Nat.dvd_sub hipe hjpe))
    (le_of_chunk (by omega) hq.symm
      (by simpa [Nat.add_sub_add_left] using Nat.dvd_sub hjpe hipe))

lemma hits_subset (n L z : ℕ) : hits n L z ⊆ Icc 1 n := by
  intro p hp
  obtain ⟨_, _, h⟩ := mem_biUnion.mp hp
  exact (mem_filter.mp h).1

private lemma large_average (n L z : ℕ) :
    ∑ j ∈ Icc 1 L, mass (largePrimes n L (z+j)) ≤ (harmonic n : ℝ) := by
  rw [← mass_Icc]
  unfold mass
  rw [← sum_biUnion (prime_disjoint n L z)]
  exact mass_mono (hits_subset n L z)

private def retained (n L z d : ℕ) : Finset ℕ :=
  (Icc 1 L).filter fun j => 2 * #(divisorsTo n (d * (z+j))) ≤ L

private noncomputable def cost (n L q : ℕ) (A B : ℝ) : ℝ :=
  B * (#(divisorsTo L q) : ℝ) + B * L * mass (largePrimes n L q) +
    A * (#(largePrimes n L q) : ℝ)

variable {n L t : ℕ} {A B D : ℝ}

private lemma total_cost (h : Admissible n L t A B D) {z : ℕ}
    (hz : (#(hits n L z) : ℝ) ≤ L * B / 4) :
    ∑ j ∈ Icc 1 L, cost n L (z+j) A B ≤ A * B * L / 2 := by
  have ha := h.small
  have hb := h.large
  have hsum : ∑ j ∈ Icc 1 L, (#(largePrimes n L (z+j)) : ℝ) ≤ L * B / 4 := by
    rw [hits, card_biUnion (prime_disjoint n L z), Nat.cast_sum] at hz
    exact hz
  unfold cost
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have hn : 0 ≤ (harmonic n : ℝ) := by rw [← mass_Icc]; exact mass_nonneg _
  have hl : 0 ≤ (harmonic L : ℝ) := by rw [← mass_Icc]; exact mass_nonneg _
  have hnum : 2 * (harmonic L : ℝ) + harmonic n ≤ A / 4 := by linarith [h.budget]
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (small_average z L) hb.le)
    (mul_le_mul_of_nonneg_left (large_average n L z) (by positivity)))
    (mul_le_mul_of_nonneg_left hsum ha.le)).trans ?_
  linarith [mul_le_mul_of_nonneg_left hnum (show 0 ≤ B * L by positivity)]

private lemma low_cost (h : Admissible n L t A B D) {d q : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (hc : cost n L q A B < A * B) : 2 * #(divisorsTo n (d*q)) ≤ L := by
  have ha := h.small
  have hb := h.large
  have hn := mass_nonneg (largePrimes n L q)
  unfold cost at hc
  have ns : 0 ≤ B * (#(divisorsTo L q) : ℝ) := by positivity
  have nm : 0 ≤ B * L * mass (largePrimes n L q) := by positivity
  have np : 0 ≤ A * (#(largePrimes n L q) : ℝ) := by positivity
  have hs : (#(divisorsTo L q) : ℝ) ≤ A := le_of_mul_le_mul_left (by linarith) hb
  have hp : (#(largePrimes n L q) : ℝ) ≤ B := le_of_mul_le_mul_left (by linarith) ha
  have hm : (L : ℝ) * mass (largePrimes n L q) ≤ A := le_of_mul_le_mul_left (by linarith) hb
  have hD := h.divisors d hd hdn
  have hbound : (#(divisorsTo n (d*q)) : ℝ) ≤ L / (2 : ℝ) :=
    (Nat.cast_le.mpr (divisorsTo_mul n d q hd)).trans (by
      rw [Nat.cast_mul]
      exact (mul_le_mul hD (truncated_bound h.length hs hp hm t) (by positivity)
        ((Nat.cast_nonneg _).trans hD)).trans h.capacity)
  exact_mod_cast (show (2 : ℝ) * #(divisorsTo n (d*q)) ≤ L by linarith)

private lemma many_retained (h : Admissible n L t A B D) {d z : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hz : (#(hits n L z) : ℝ) ≤ L * B / 4) :
    L ≤ 2 * #(retained n L z d) := by
  have ha := h.small
  have hb := h.large
  have hsum : ∑ _ ∈ Icc 1 L, A * B ≤ ∑ j ∈ Icc 1 L,
      (cost n L (z+j) A B + A * B *
        (if 2 * #(divisorsTo n (d * (z+j))) ≤ L then 1 else 0)) := by
    apply sum_le_sum
    intro j _
    split_ifs with hj
    · have hn := mass_nonneg (largePrimes n L (z+j))
      have hc : 0 ≤ cost n L (z+j) A B := by unfold cost; positivity
      linarith
    · have hc := le_of_not_gt (mt (low_cost h hd hdn (q := z+j)) hj)
      simpa using hc
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, sum_add_distrib,
    ← mul_sum, sum_boole] at hsum
  have hf := hsum.trans (add_le_add_left (total_cost h hz) _)
  change (L : ℝ) * (A * B) ≤ A * B * L / 2 + A * B * #(retained n L z d) at hf
  have hr : (L : ℝ) ≤ 2 * #(retained n L z d) :=
    le_of_mul_le_mul_left (by linarith) (show 0 < A * B by positivity)
  exact_mod_cast hr

private def row (m L : ℕ) (i : Fin n) : Finset ℕ :=
  let d := i.val + 1
  (retained n L (m/d) d).image fun j => d * (m/d + j)

private lemma row_spec {m x : ℕ} {i : Fin n} (h : x ∈ row m L i) :
    (m < x ∧ x < m + (n*L+1) ∧ i.val + 1 ∣ x) ∧ 2 * #(divisorsTo n x) ≤ L := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp h
  obtain ⟨hjI, hkept⟩ := mem_filter.mp hj
  obtain ⟨hj1, hjL⟩ := mem_Icc.mp hjI
  refine ⟨⟨?_, ?_, dvd_mul_right _ _⟩, hkept⟩
  · exact (Nat.lt_mul_div_succ m (Nat.succ_pos i.val)).trans_le
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left hj1 _))
  · rw [Nat.mul_add]
    have h₁ := Nat.mul_div_le m (i.val+1)
    have h₂ := Nat.mul_le_mul (show i.val+1 ≤ n from i.isLt) hjL
    omega

private lemma hall {m : ℕ} (h : Admissible n L t A B D)
    (hz : ∀ d ∈ Icc 1 n, (#(hits n L (m / d)) : ℝ) ≤ L * B / 4) :
    HasDivisibleDistinctTuple n m (n*L+1) := by
  suffices hh : ∀ s : Finset (Fin n), #s ≤ #(s.biUnion (row m L)) by
    obtain ⟨f, hf, hr⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp hh
    exact ⟨f, hf, fun i => (row_spec (hr i)).1⟩
  intro s
  let r (i : Fin n) (x : ℕ) := x ∈ row m L i
  let K := (L+1)/2
  have hK : 0 < K := by have := h.length; unfold K; omega
  apply Nat.le_of_mul_le_mul_right _ hK
  classical
  apply card_mul_le_card_mul r
  · intro i hi
    have hrow : row m L i ⊆ s.biUnion (row m L) := fun _ hx =>
      mem_biUnion.mpr ⟨i, hi, hx⟩
    have hlow := many_retained h (d := i.val+1) (Nat.succ_pos i.val) i.isLt
      (hz (i.val+1) (mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩))
    have hcard : K ≤ #(row m L i) := by
      unfold row
      dsimp only
      rw [card_image_of_injective]
      · unfold K
        omega
      · intro j k heq
        exact Nat.add_left_cancel (Nat.mul_left_cancel (Nat.succ_pos i.val) heq)
    refine hcard.trans (card_le_card ?_)
    intro x hx
    exact mem_filter.mpr ⟨hrow hx, hx⟩
  · intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    have hcap := (row_spec hi).2
    refine le_trans ?_ (show #(divisorsTo n x) ≤ K by unfold K; omega)
    apply card_le_card_of_injOn (fun j : Fin n => j.val+1)
    · intro j hj
      have hr : x ∈ row m L j := (mem_filter.mp hj).2
      exact mem_divisorsTo.mpr ⟨⟨Nat.succ_pos _, j.isLt⟩, (row_spec hr).1.2.2⟩
    · intro j _ k _ heq
      exact Fin.ext (Nat.succ.inj heq)

/-- A necessary condition for failure involving just one row. -/
theorem row_certificate {m : ℕ} (h : Admissible n L t A B D)
    (hfail : ¬ HasDivisibleDistinctTuple n m (n*L+1)) :
    ∃ d ∈ Icc 1 n, L * B / 4 < (#(hits n L (m / d)) : ℝ) := by
  by_contra! hh
  exact hfail (hall h hh)

end Erdos711
