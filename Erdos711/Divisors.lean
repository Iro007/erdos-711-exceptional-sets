module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Tactic

@[expose] public section

/-!
# A weighted bound for truncated divisors

Peeling a least divisor above the cutoff creates either a large prime
or a product of two small divisors. Count short factorizations by their
choices, and long ones by the reciprocal mass of the factors peeled.
-/

open Finset
namespace Erdos711

/-- The divisors of `x` in the range of requested moduli. -/
def divisorsTo (n x : ℕ) : Finset ℕ := (Icc 1 n).filter (· ∣ x)

/-- Primes relevant to the large-factor test at a single quotient. -/
def largePrimes (n L q : ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun p => p.Prime ∧ L < p ∧ p ∣ q

noncomputable def mass (s : Finset ℕ) : ℝ := ∑ p ∈ s, (p : ℝ)⁻¹

@[simp] lemma mem_divisorsTo {x n d : ℕ} :
    d ∈ divisorsTo n x ↔ (1 ≤ d ∧ d ≤ n) ∧ d ∣ x := by
  simp [divisorsTo]

@[simp] lemma mem_largePrimes {n L q p : ℕ} :
    p ∈ largePrimes n L q ↔ (1 ≤ p ∧ p ≤ n) ∧ p.Prime ∧ L < p ∧ p ∣ q := by
  simp [largePrimes]

lemma mass_nonneg (s : Finset ℕ) : 0 ≤ mass s := by
  unfold mass
  positivity

lemma mass_mono {s t : Finset ℕ} (h : s ⊆ t) : mass s ≤ mass t :=
  sum_le_sum_of_subset_of_nonneg h (by intros; positivity)

lemma mass_Icc (n : ℕ) : mass (Icc 1 n) = (harmonic n : ℝ) := by
  simp [mass, harmonic_eq_sum_Icc]

lemma divisorsTo_mul (n d q : ℕ) (hd : 0 < d) :
    #(divisorsTo n (d * q)) ≤ #d.divisors * #(divisorsTo n q) := by
  let pairs := d.divisors ×ˢ divisorsTo n q
  have h : divisorsTo n (d * q) ⊆ pairs.image (fun z => z.1 * z.2) := by
    intro e he
    obtain ⟨⟨he1, hen⟩, heq⟩ := mem_divisorsTo.mp he
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp heq
    have hb1 := Nat.pos_of_mul_pos_left he1
    have hbn := (Nat.le_of_dvd he1 (dvd_mul_left b a)).trans hen
    exact mem_image.mpr ⟨(a, b), mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨ha, hd.ne'⟩, mem_divisorsTo.mpr ⟨⟨hb1, hbn⟩, hb⟩⟩, rfl⟩
  simpa [pairs] using (card_le_card h).trans card_image_le

private def composites (L q : ℕ) : Finset ℕ :=
  (((divisorsTo L q ×ˢ divisorsTo L q).image fun z => z.1 * z.2)).filter (L < ·)

private def atoms (n L q : ℕ) := composites L q ∪ largePrimes n L q

private lemma card_composites (L q : ℕ) :
    #(composites L q) ≤ #(divisorsTo L q) ^ 2 := by
  unfold composites
  exact (card_filter_le _ _).trans (card_image_le.trans (by rw [card_product, sq]))

private lemma mass_atoms {n L q : ℕ} (hL : 0 < L) :
    mass (atoms n L q) ≤ (#(divisorsTo L q) : ℝ)^2 / L + mass (largePrimes n L q) := by
  have hU : mass (atoms n L q) ≤ mass (composites L q) + mass (largePrimes n L q) := by
    unfold mass atoms
    exact (le_add_of_nonneg_right (sum_nonneg (s := composites L q ∩ largePrimes n L q)
      (f := fun p : ℕ => (p : ℝ)⁻¹) (by intros; positivity))).trans_eq
        sum_union_inter
  refine hU.trans (add_le_add_left ?_ _)
  calc
    mass (composites L q) ≤ ∑ _ ∈ composites L q, (L : ℝ)⁻¹ := by
      apply sum_le_sum
      intro p hp
      exact inv_anti₀ (by positivity : 0 < (L : ℝ)) (by exact_mod_cast (mem_filter.mp hp).2.le)
    _ = (#(composites L q) : ℝ) / L := by simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast card_composites L q) (by positivity)

/-- A least divisor above L cannot have a proper factor above L. -/
private lemma find_atom {n L q e : ℕ} (hL : 0 < L) (hle : L < e)
    (hen : e ≤ n) (he : e ∣ q) :
    ∃ c ∈ atoms n L q, c ∣ e := by
  let s := (Icc (L+1) e).filter (· ∣ e)
  obtain ⟨c, hc, hmin⟩ := exists_min_image s id
    ⟨e, mem_filter.mpr ⟨mem_Icc.mpr ⟨hle, le_rfl⟩, dvd_refl _⟩⟩
  obtain ⟨hcI, hce⟩ := mem_filter.mp hc
  obtain ⟨hlc, hcel⟩ := mem_Icc.mp hcI
  have hcq := hce.trans he
  refine ⟨c, mem_union.mpr ?_, hce⟩
  by_cases hp : c.Prime
  · exact .inr (mem_largePrimes.mpr ⟨⟨hp.pos, hcel.trans hen⟩, hp, hlc, hcq⟩)
  left
  have small : ∀ a, a < c → a ∣ c → a ∈ divisorsTo L q := by
    intro a ha hac
    have hal : a ≤ L := by
      by_contra! h
      exact ha.not_ge (hmin a (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨h, ha.le.trans hcel⟩, hac.trans hce⟩))
    exact mem_divisorsTo.mpr ⟨⟨Nat.pos_of_dvd_of_pos hac (by omega), hal⟩, hac.trans hcq⟩
  obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ c)).mp hp
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(a,b), mem_product.mpr ⟨small a ha ?_, small b hb ?_⟩,
    hab⟩, hlc⟩
  · exact ⟨b, hab.symm⟩
  · exact ⟨a, hab.symm.trans (Nat.mul_comm _ _)⟩

private lemma peel {n L q k : ℕ} (hL : 0 < L) (hk : k ≤ n) :
    (#(divisorsTo k q) : ℝ) ≤ #(divisorsTo L q) +
      ∑ c ∈ atoms n L q, (#(divisorsTo (k / c) q) : ℝ) := by
  let blocks (c : ℕ) := (divisorsTo (k / c) q).image (c * ·)
  have sub : divisorsTo k q ⊆ divisorsTo L q ∪ (atoms n L q).biUnion blocks := by
    intro e he
    obtain ⟨⟨he1, hek⟩, heq⟩ := mem_divisorsTo.mp he
    rw [mem_union]
    by_cases h : e ≤ L
    · exact .inl (mem_divisorsTo.mpr ⟨⟨he1, h⟩, heq⟩)
    obtain ⟨c, hc, b, rfl⟩ := find_atom hL (lt_of_not_ge h) (hek.trans hk) heq
    have hc1 := Nat.pos_of_mul_pos_right he1
    have hb1 := Nat.pos_of_mul_pos_left he1
    have hbk := (Nat.le_div_iff_mul_le hc1).mpr ((Nat.mul_comm b c).le.trans hek)
    exact .inr (mem_biUnion.mpr ⟨c, hc, mem_image.mpr ⟨b,
      mem_divisorsTo.mpr ⟨⟨hb1, hbk⟩, (dvd_mul_left b c).trans heq⟩, rfl⟩⟩)
  have hn := (card_le_card sub).trans (card_union_le _ _)
  have hsum : #((atoms n L q).biUnion blocks) ≤
      ∑ c ∈ atoms n L q, #(divisorsTo (k / c) q) :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  exact_mod_cast hn.trans (Nat.add_le_add_left hsum _)

private lemma peel_iterate {n L q : ℕ} (hL : 0 < L) (t k : ℕ) (hk : k ≤ n) :
    (#(divisorsTo k q) : ℝ) ≤
      #(divisorsTo L q) * (1 + (#(atoms n L q) : ℝ)) ^ t +
        k * mass (atoms n L q) ^ (t + 1) := by
  let C := atoms n L q
  have hw := mass_nonneg C
  induction t generalizing k with
  | zero =>
    simp only [pow_zero, mul_one, zero_add, pow_one]
    refine (peel hL hk).trans (add_le_add_right ?_ _)
    rw [mass, mul_sum]
    apply sum_le_sum
    intro c _
    rw [← div_eq_mul_inv]
    have hc : #(divisorsTo (k / c) q) ≤ k / c := by
      simpa [divisorsTo, Nat.card_Icc] using
        (card_filter_le (Icc 1 (k / c)) (· ∣ q))
    exact (Nat.cast_le.mpr hc).trans Nat.cast_div_le
  | succ t ih =>
    let a : ℝ := #(divisorsTo L q)
    let u := 1 + (#C : ℝ)
    have hu : 1 ≤ u := le_add_of_nonneg_right (by positivity)
    have ha : 0 ≤ a := by unfold a; positivity
    refine (peel hL hk).trans ?_
    calc
      a + ∑ c ∈ C, (#(divisorsTo (k / c) q) : ℝ)
          ≤ a + ∑ c ∈ C, (a * u ^ t + (k : ℝ) * mass C ^ (t+1) * (c : ℝ)⁻¹) := by
        apply add_le_add_right
        apply sum_le_sum
        intro c _
        refine (ih (k / c) ((Nat.div_le_self _ _).trans hk)).trans (add_le_add_right ?_ _)
        calc
          ((k / c : ℕ) : ℝ) * mass C ^ (t+1)
              ≤ (k / (c : ℝ)) * mass C ^ (t+1) :=
            mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
          _ = _ := by ring
      _ = a + (#C * (a * u ^ t) + k * mass C ^ (t+1) * mass C) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
        rfl
      _ ≤ a * u ^ (t+1) + k * mass C ^ (t+1+1) := by
        have h := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := t) hu) ha
        rw [pow_succ u, pow_succ (mass C) (t+1)]
        unfold u at *
        linarith

/-- The short term counts choices. The long term pays for r successive
factors with the product of their reciprocals. Here r = t + 1. -/
theorem truncated_bound {n L q : ℕ} {A B : ℝ} (hL : 0 < L)
    (hs : (#(divisorsTo L q) : ℝ) ≤ A)
    (hp : (#(largePrimes n L q) : ℝ) ≤ B)
    (hm : (L : ℝ) * mass (largePrimes n L q) ≤ A) (t : ℕ) :
    (#(divisorsTo n q) : ℝ) ≤
      A * (1 + A ^ 2 + B) ^ t + n * ((A ^ 2 + A) / L) ^ (t+1) := by
  have hA := le_trans (by positivity) hs
  have hB := le_trans (by positivity) hp
  have hsize : (1 : ℝ) + #(atoms n L q) ≤ 1 + A ^ 2 + B := by
    have h := (card_union_le (composites L q) (largePrimes n L q)).trans
      (Nat.add_le_add_right (card_composites _ _) _)
    have h' : (#(atoms n L q) : ℝ) ≤ (#(divisorsTo L q) : ℝ) ^ 2 + #(largePrimes n L q) := by
      unfold atoms
      exact_mod_cast h
    linarith [pow_le_pow_left₀ (by positivity) hs 2]
  have hmass : mass (atoms n L q) ≤ (A ^ 2 + A) / L := by
    rw [add_div]
    refine (mass_atoms hL).trans (add_le_add ?_ ?_)
    · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2) (by positivity)
    · exact (le_div_iff₀' (by positivity : 0 < (L : ℝ))).mpr hm
  exact (peel_iterate hL t n le_rfl).trans (add_le_add
    (mul_le_mul hs (pow_le_pow_left₀ (by positivity) hsize _) (by positivity) hA)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mass_nonneg _) hmass _) (by positivity)))

end Erdos711
