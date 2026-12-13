module

public import Quench.Protocol.Tilt

/-!
# Integrating paired gap estimates

The ordinary gaps of any ordered word sum to less than one. An
exponential tilt of rate a thus costs at most exp a. Extending the
gap integral to the whole positive orthant leaves a product of
one-dimensional integrals. Choosing the order as the tilt gives the
factorial bound with the original moment exponent.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open MeasureTheory

variable {a b C : ℝ} {n : ℕ} {x : Angles n}

def gapProduct (b : ℝ) (τ : Equiv.Perm (Fin n)) (x : Angles n) :=
  ∏ j, (min (gaps n x j) (gaps n x (τ j))) ^ (-b)

def envelope (a C b : ℝ) (n : ℕ) (x : Angles n) :=
  Real.exp a * C^n * ∏ j, tilted a b (gaps n x j)

def orderEnvelope (C b : ℝ) : Majorant := fun n => envelope n C b n

theorem envelope_nonneg (ha : 0 ≤ a) (hc : 0 ≤ C) (b : ℝ) (n : ℕ) (x : Angles n) :
    0 ≤ envelope a C b n x :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hc _))
    (Finset.prod_nonneg fun _ _ => mul_nonneg (Real.rpow_nonneg ha b) (density_nonneg _ _))

theorem Ordered.tilted_prod (ho : Ordered x) (ha : 0 < a) (b : ℝ) :
    (∏ j, tilted a b (gaps n x j)) =
      Real.exp (-(a*(∑ j, gaps n x j))) *
        ((a^b)^n * ∏ j, singular b (a*gaps n x j)) := by
  have he (j) : tilted a b (gaps n x j) =
      Real.exp (-(a*gaps n x j)) * (a^b * singular b (a*gaps n x j)) := by
    rw [tilted,density,indicator_of_mem (mem_Ioi.mpr (mul_pos ha (ho.gaps_pos _)))]
    ring
  simp only [he,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← Real.exp_sum,Finset.sum_neg_distrib,← Finset.mul_sum]

theorem Ordered.gap_domination (ho : Ordered x) (ha : 0 < a) (hc : 0 ≤ C)
    (b : ℝ) (τ : Equiv.Perm (Fin n)) : C^n * gapProduct b τ x ≤ envelope a C b n x := by
  have h := paired_bound τ ha ho.gaps_pos b
  rw [Fintype.card_fin] at h
  have he : 1 ≤ Real.exp a * Real.exp (-(a*(∑ j, gaps n x j))) := by
    rw [← Real.exp_add,Real.one_le_exp_iff]
    have ht := mul_le_mul_of_nonneg_left ho.sum_gaps_lt.le ha.le
    linarith
  have hp : 0 ≤ gapProduct b τ x := Finset.prod_nonneg fun _ _ =>
    Real.rpow_nonneg (lt_min (ho.gaps_pos _) (ho.gaps_pos _)).le _
  rw [envelope,ho.tilted_prod ha]
  calc
    _ ≤ C^n * (1 * gapProduct b τ x) := by rw [one_mul]
    _ ≤ C^n * ((Real.exp a * Real.exp (-(a*(∑ j, gaps n x j)))) *
        ((a^b)^n * ∏ j, singular b (a*gaps n x j))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul he h hp (by positivity)) (pow_nonneg hc _)
    _ = _ := by ring

theorem envelope_integrable (ha : 0 < a) (hb : b < 1/2) (C : ℝ) (n : ℕ) :
    Integrable (envelope a C b n) :=
  (gaps_integrable (tilted_integrable ha hb) n).const_mul _

theorem envelope_integral (ha : 0 < a) (hb : b < 1/2) (C : ℝ) (n : ℕ) :
    (∫ x, envelope a C b n x) =
      Real.exp a * (C * normalizer b * a ^ (b-1)) ^ n := by
  unfold envelope
  rw [integral_const_mul,gaps_integral (tilted_integrable ha hb),tilted_integral ha hb]
  ring

theorem orderEnvelope_nonneg (hc : 0 ≤ C) (b : ℝ) (n : ℕ) (x : Angles n) :
    0 ≤ orderEnvelope C b n x := envelope_nonneg (Nat.cast_nonneg _) hc b n x

theorem orderEnvelope_integrable (hb : b < 1/2) (C : ℝ) (n : ℕ) :
    Integrable (orderEnvelope C b n) := by
  by_cases h : n = 0
  · subst n
    simp [orderEnvelope]
  exact envelope_integrable (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) hb C n

theorem orderEnvelope_integral (hn : 0 < n) (hb : b < 1/2) (C : ℝ) :
    (∫ x, orderEnvelope C b n x) =
      (Real.exp 1 * C * normalizer b * (n:ℝ) ^ (b-1)) ^ n := by
  rw [orderEnvelope,envelope_integral (Nat.cast_pos.mpr hn) hb,
    show Real.exp n = Real.exp 1 ^ n by simp]
  ring

theorem orderEnvelope_factorial (hc : 0 ≤ C) (hb : b < 1/2) (n : ℕ) :
    (∫ x, orderEnvelope C b n x) ≤
      (Real.exp 1 * C * normalizer b) ^ n * (n.factorial : ℝ) ^ (b-1) := by
  by_cases hn : n = 0
  · subst n
    have hz : volume (univ : Set (Angles 0)) = 1 :=
      Measure.pi_empty_univ (fun _ : Fin 0 => (volume : Measure ℝ))
    simp [orderEnvelope,envelope,measureReal_def,hz]
  rw [orderEnvelope_integral (Nat.pos_of_ne_zero hn) hb,mul_pow,← Real.rpow_mul_natCast
    (Nat.cast_nonneg n),mul_comm (b-1),Real.rpow_natCast_mul (Nat.cast_nonneg n)]
  have hp := normalizer_pos hb
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (by exact_mod_cast Nat.factorial_le_pow n) (by linarith)

theorem orderEnvelope_tail (hc : 0 ≤ C) (hb : b < 1/2) {R : ℝ} (hr : 0 ≤ R) :
    Summable (fun n => (∫ x, orderEnvelope C b n x) * R ^ n) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ) ^ (b-1)) atTop (𝓝 0) := by
    rw [show b-1 = -(1-b) by ring]
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < 1-b)).comp tendsto_natCast_atTop_atTop
  have hp := normalizer_pos hb
  have he := (((ht.const_mul (Real.exp 1 * C * normalizer b)).mul_const R).eventually_lt_const
    (show Real.exp 1 * C * normalizer b * 0 * R < 1/2 by norm_num))
  apply (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [he,eventually_gt_atTop (0:ℕ)] with n hn h0
  rw [orderEnvelope_integral h0 hb,← mul_pow,Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by positivity) hn.le _

end Quench.Protocol
end
