module

public import Erdos711.Rows
public import Erdos711.Growth

@[expose] public section

/-! # Numerical hypotheses for polynomial row lengths -/

open Filter Finset
namespace Erdos711

lemma log_bound {a : ℝ} (ha : 0 < a) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * Real.log n ≤ (n : ℝ)^a := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop ha).bound (inv_pos.mpr hC))] with n h
  simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (n : ℝ)^a by positivity)] at h
  exact (le_inv_mul_iff₀ hC).mp ((le_abs_self _).trans h)

lemma harmonic_bound {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 32 * (harmonic n : ℝ) ≤ (n : ℝ)^a := by
  filter_upwards [log_bound ha (show (0 : ℝ) < 64 by norm_num),
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 64]
    with n h h'
  change (64 : ℝ) ≤ (n : ℝ)^a at h'
  linarith [harmonic_le_one_add_log n]

private lemma compare_powers {x L a b u : ℝ} (t : ℕ)
    (hx : 1 ≤ x) (ha : 0 < a) (hab : 2*a ≤ b) (hL : x^u ≤ L) :
    x^a * (x^a * (1 + (x^a)^2 + x^b)^t + x * (((x^a)^2 + x^a) / L)^(t+1)) ≤
      3^t * x^(2*a + b*t) + 2^(t+1) * x^(a + 1 + (2*a-u)*(t+1 : ℝ)) := by
  have hx' : 0 < x := by linarith
  have hl : 0 < L := (Real.rpow_pos_of_pos hx' u).trans_le hL
  have ha1 := Real.one_le_rpow hx ha.le
  have ha2 : (x^a)^2 = x^(2*a) := by rw [two_mul, Real.rpow_add hx', sq]
  have hab' : (x^a)^2 ≤ x^b := by
    rw [ha2]
    exact Real.rpow_le_rpow_of_exponent_le hx hab
  have h₁ : 1 + (x^a)^2 + x^b ≤ 3 * x^b := by nlinarith
  have h₂ : ((x^a)^2 + x^a) / L ≤ 2 * x^(2*a-u) := by
    rw [Real.rpow_sub hx', ← mul_div_assoc]
    exact div_le_div₀ (by positivity) (by rw [← ha2]; nlinarith) (by positivity) hL
  rw [mul_add]
  apply add_le_add
  · calc
      _ ≤ x^a * (x^a * (3*x^b)^t) := by gcongr
      _ = _ := by
        rw [Real.rpow_add hx', Real.rpow_mul_natCast hx'.le, ← ha2, mul_pow]
        ring
  · calc
      _ ≤ x^a * (x * (2*x^(2*a-u))^(t+1)) := by gcongr
      _ = _ := by
        rw [Real.rpow_add hx', Real.rpow_add hx', Real.rpow_one,
          ← Nat.cast_succ, Real.rpow_mul_natCast hx'.le, Nat.succ_eq_add_one, mul_pow]
        ring

private lemma pick_small {t : ℕ} {u b : ℝ} (hb : 0 < b) (hbu : b*t < u)
    (hu : 1 < u*((t : ℝ)+2)) :
    ∃ a : ℝ, 0 < a ∧ 2*a ≤ b ∧ 2*a+b*t < u ∧ a+1+(2*a-u)*(t+1 : ℝ) < u := by
  have hp : 0 < 2*(t : ℝ)+3 := by positivity
  have h₁ : 0 < (u-b*t)/4 := by linarith
  have h₂ : 0 < (u*((t : ℝ)+2)-1) / (2*(2*t+3)) := by
    exact div_pos (sub_pos.mpr hu) (by positivity)
  let a := min (b/2) (min ((u-b*t)/4) ((u*((t : ℝ)+2)-1) / (2*(2*t+3))))
  have hmin := min_le_right (b/2) (min ((u-b*t)/4) ((u*((t : ℝ)+2)-1) / (2*(2*t+3))))
  have ha : 0 < a := lt_min (half_pos hb) (lt_min h₁ h₂)
  have ha₁ : a ≤ b/2 := min_le_left _ _
  have ha₂ : a ≤ (u-b*t)/4 := hmin.trans (min_le_left _ _)
  have ha₃ : a * (2*(2*t+3)) ≤ u*((t : ℝ)+2)-1 :=
    (le_div_iff₀ (by positivity)).mp (hmin.trans (min_le_right _ _))
  exact ⟨a, ha, by linarith, by linarith, by linarith⟩

theorem admissible_eventually {t : ℕ} {u b : ℝ} (hb : 0 < b) (hbu : b*t < u)
    (hu : 1 < u*((t : ℝ)+2)) (hu' : u ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∃ A D : ℝ,
      Admissible n ⌈(n : ℝ)^u⌉₊ t A ((n : ℝ)^b) D := by
  obtain ⟨a, ha, hab, h₁, h₂⟩ := pick_small hb hbu hu
  filter_upwards [eventually_ge_atTop 1, uniform_divisor_bound ha, harmonic_bound ha,
    eventually_absorb h₁ (4*3^t), eventually_absorb h₂ (4*2^(t+1))] with n hn hd hh h₃ h₄
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let L := ⌈(n : ℝ)^u⌉₊
  have hl : (n : ℝ)^u ≤ L := Nat.le_ceil _
  have hl' : 0 < L := Nat.ceil_pos.mpr (by positivity)
  refine ⟨(n : ℝ)^a, (n : ℝ)^a, hl', by positivity, by positivity, ?_, hd, ?_⟩
  · have hln : L ≤ n := Nat.ceil_le.mpr
      ((Real.rpow_le_rpow_of_exponent_le hn' hu').trans_eq (Real.rpow_one _))
    have hmono : (harmonic L : ℝ) ≤ harmonic n := by
      rw [← mass_Icc, ← mass_Icc]
      exact mass_mono (Icc_subset_Icc le_rfl hln)
    change 16 * ((harmonic L : ℝ) + harmonic n) ≤ (n : ℝ)^a
    linarith
  · refine (compare_powers t hn' ha hab hl).trans ?_
    change _ ≤ (L : ℝ)/2
    linarith

end Erdos711
