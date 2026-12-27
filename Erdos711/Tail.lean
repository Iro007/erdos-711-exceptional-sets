module

public import Erdos711.Counting
public import Erdos711.Parameters

@[expose] public section

/-! # Exponentially small exceptional fractions in translated blocks -/

open Filter Finset Real
namespace Erdos711

private lemma choose_moment {x y : ℝ} (hx' : 0 < x) (hx : 1 ≤ log x) (hy : 4 * log x ≤ y) :
    ∃ k : ℕ, (k : ℝ) ≤ y ∧ y/4 ≤ k * log x ∧ x^(k+1) ≤ exp y := by
  let k := ⌊y / (2 * log x)⌋₊
  have hl : 0 < log x := by linarith
  have hy' : 0 < y := by linarith
  have hu : (k : ℝ) * (2 * log x) ≤ y :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hd : y < ((k : ℝ) + 1) * (2 * log x) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  refine ⟨k, ?_, by linarith, ?_⟩
  · nlinarith [Nat.cast_nonneg (α := ℝ) k]
  · rw [← exp_log (pow_pos hx' (k+1)), log_pow, exp_le_exp, Nat.cast_succ]
    linarith

private lemma decay {x b y H : ℝ} {k : ℕ} (hx : 2 ≤ x)
    (hb : 0 < b) (hy : 32 / b * log x ≤ y) (hh : 8*H ≤ x^(b/2)) (hh0 : 0 ≤ H)
    (hk : y/4 ≤ k * log x) :
    2*x * (8*H/x^b)^k ≤ exp (-(b/16) * y) := by
  have hx' : 0 < x := by linarith
  have hi : 8*H/x^b ≤ exp (log x * (-(b/2))) := by
    rw [← rpow_def_of_pos hx', show -(b/2) = b/2-b by ring, rpow_sub hx']
    exact div_le_div_of_nonneg_right hh (by positivity)
  calc
    _ ≤ x^2 * exp (log x * (-(b/2)))^k := by
      apply mul_le_mul (by nlinarith) (pow_le_pow_left₀ (by positivity) hi _) (by positivity)
        (by positivity)
    _ = exp (2*log x + k * (log x * (-(b/2)))) := by
      rw [exp_add, exp_nat_mul, two_mul, exp_add, exp_log hx', sq]
    _ ≤ _ := by
      rw [exp_le_exp]
      have h₁ : 32 * log x ≤ y * b := (div_le_iff₀ hb).mp (by rwa [div_mul_eq_mul_div] at hy)
      linarith [mul_le_mul_of_nonneg_left hk hb.le]

/-- A parameterized version using exponent b for the per-quotient prime budget. -/
theorem translated_tail_of_budget {t : ℕ} {u b c : ℝ}
    (hu : 1 < u*((t : ℝ)+2)) (hu' : u ≤ 1) (hb : 0 < b) (hbu : b*t < u)
    (hc : 0 < c) (hcu : c < u+b) :
    ∀ᶠ n : ℕ in atTop, ∀ M T : ℕ, exp ((n : ℝ)^c) ≤ T →
      (#(failures n ⌈(n : ℝ)^u⌉₊ M T) : ℝ) ≤ T * exp (-(b/16) * (n : ℝ)^c) := by
  filter_upwards [admissible_eventually hb hbu hu hu',
    harmonic_bound (half_pos hb), eventually_absorb hcu 8, log_bound hc (by norm_num : (0:ℝ) < 4),
    log_bound hc (show 0 < 32/b by positivity), eventually_ge_atTop 2,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hn hh hlen hy hy' hn2 hlog
  intro M T hT
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hx' : (0 : ℝ) < n := by linarith
  obtain ⟨A, D, hadm⟩ := hn
  obtain ⟨k, hku, hkl, hkp⟩ := choose_moment hx' hlog hy
  have hsize : 8 * (k : ℝ) ≤ (⌈(n : ℝ)^u⌉₊ : ℝ) * (n : ℝ)^b := by
    rw [rpow_add hx'] at hlen
    exact ((mul_le_mul_of_nonneg_left hku (by norm_num : (0:ℝ) ≤ 8)).trans hlen).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  have hh0 : 0 ≤ (harmonic n : ℝ) := by rw [← mass_Icc]; exact mass_nonneg _
  have hc' := decay hx hb hy' (by linarith : 8 * (harmonic n : ℝ) ≤ (n : ℝ)^(b/2)) hh0 hkl
  refine (finite_tail hadm hsize M T).trans ?_
  calc
    _ ≤ (n : ℝ) * ((T + (T : ℝ)) * (8 * (harmonic n : ℝ) / (n : ℝ)^b)^k) := by
      have := hkp.trans hT
      gcongr
    _ = (T : ℝ) * (2 * n * (8 * (harmonic n : ℝ) / (n : ℝ)^b)^k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc' (by positivity)

private lemma choose_budget {u c t : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hc : c < u + u/t) : ∃ b : ℝ, 0 < b ∧ b*t < u ∧ c < u+b := by
  have hlt : max 0 (c-u) < u/t := max_lt (by positivity) (by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_between hlt
  exact ⟨b, (max_lt_iff.mp hb).1, (lt_div_iff₀ ht).mp hb',
    by linarith [(max_lt_iff.mp hb).2]⟩

/-- Stretched-exponential bound for the number of exceptional starting points
in *any* sufficiently long block. The paper uses λ for u. -/
theorem translated_tail {t : ℕ} {u c : ℝ}
    (ht : 0 < t) (hu : 1/((t : ℝ)+2) < u) (hu' : u ≤ 1)
    (hc : 0 < c) (hcu : c < u + u/t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ M T : ℕ, exp ((n : ℝ)^c) ≤ T →
      (#(failures n ⌈(n : ℝ)^u⌉₊ M T) : ℝ) ≤ T * exp (-C * (n : ℝ)^c) := by
  have hu₀ : 0 < u := lt_trans (by positivity) hu
  obtain ⟨b, hb, hbu, hc'⟩ := choose_budget (by exact_mod_cast ht : (0:ℝ) < t) hu₀ hcu
  exact ⟨b/16, by positivity,
    translated_tail_of_budget ((div_lt_iff₀ (by positivity)).mp hu) hu' hb hbu hc hc'⟩

end Erdos711
