module

public import Kpz.Profile.WaveUniformLarge
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Stability under a quadratic error in a long observation interval

The squared Hilbert--Schmidt norm has a derivative even when the norm
itself vanishes. A strictly positive comparison curve allows us to
start at zero without dividing by that norm.
-/

@[expose] public section

noncomputable section

open Real Set Filter Metric
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate

variable {d N T : ℝ}

/-- The scalar differential inequality obtained from the dissipative
part of the moving Schur basis. Only the squared norm is differentiated. -/
structure EnergyBound (y : ℝ → ℝ) (N d T : ℝ) : Prop where
  initial : y 0 = 0
  positive : ∀ t ∈ Icc 0 T, 0 ≤ y t
  continuous : ContinuousOn y (Icc 0 T)
  growth : ∀ t ∈ Ico 0 T, ∃ v, HasDerivWithinAt (fun u => y u ^ 2) v (Ici t) t ∧
    v ≤ 2 * y t * (4 * y t ^ 2 + 2 * N^33/d^2)

private lemma forcing_small (hN : 16 ≤ N) (hd : N^24 ≤ d) :
    4 * (N^34/d^2)^2 < N^33/d^2 := by
  have hn : 1 ≤ N := by linarith only [hN]
  have hn₀ := zero_lt_one.trans_le hn
  have hd₀ : 0 < d := (pow_pos hn₀ _).trans_le hd
  have hu : 4*N^35 < d^2 := calc
    _ < N*N^35 := mul_lt_mul_of_pos_right (by linarith only [hN]) (by positivity)
    _ = N^36 := by ring
    _ ≤ (N^24)^2 := by rw [← pow_mul]; exact pow_le_pow_right₀ hn (by decide)
    _ ≤ d^2 := pow_le_pow_left₀ (by positivity) hd _
  field_simp
  linarith only [hu]

private lemma energy_barrier (hN : 16 ≤ N) (hT : T ≤ N / 4)
    (hd : N^24 ≤ d) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 < (1+3*t)*(N^33/d^2) ∧ (1+3*t)*(N^33/d^2) ≤ N^34/d^2 := by
  have hn : 0 < N := by linarith only [hN]
  have hd₀ : 0 < d := (pow_pos hn _).trans_le hd
  have ht₀ := ht.1
  refine ⟨by positivity, ?_⟩
  rw [← mul_div_assoc, show N^34 = N*N^33 by ring]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [hN,hT,ht.2]) (by positivity)) (by positivity)

theorem EnergyBound.stable {y : ℝ → ℝ} (h : EnergyBound y N d T)
    (hN : 16 ≤ N) (hT : T ≤ N / 4) (hd : N^24 ≤ d) {t : ℝ} (ht : t ∈ Icc 0 T) :
    y t ≤ N^34/d^2 := by
  choose! v hv hv' using h.growth
  let B (u : ℝ) := (1+3*u)*(N^33/d^2)
  have hB : ∀ u, HasDerivAt (fun r => (B r)^2) (2*B u*(3*(N^33/d^2))) u := by
    intro u
    have hg : HasDerivAt B (3*(N^33/d^2)) u := by
      simpa using (((hasDerivAt_id' u).const_mul 3).const_add 1).mul_const (N^33/d^2)
    simpa using! hg.pow 2
  have hx : ∀ u ∈ Ico 0 T, y u^2 = B u^2 → v u < 2*B u*(3*(N^33/d^2)) := by
    intro u hu he
    have hu' := Ico_subset_Icc_self hu
    obtain ⟨hp,hl⟩ := energy_barrier hN hT hd hu'
    have hy : y u = B u := by
      exact (sq_eq_sq₀ (h.positive u hu') hp.le).mp he
    refine (hv' u hu).trans_lt ?_
    rw [hy]
    apply mul_lt_mul_of_pos_left _ (mul_pos (by norm_num) hp)
    rw [mul_div_assoc]
    have hf : (B u)^2 ≤ (N^34/d^2)^2 := pow_le_pow_left₀ hp.le hl 2
    linarith only [forcing_small hN hd, hf]
  obtain ⟨hp,hl⟩ := energy_barrier hN hT hd ht
  refine le_trans (b := B t) ?_ hl
  refine (sq_le_sq₀ (h.positive t ht) hp.le).mp ?_
  exact image_le_of_deriv_right_lt_deriv_boundary
    (f := fun u => y u ^ 2) (h.continuous.pow 2) hv
    (by rw [h.initial]; simpa using sq_nonneg (B 0)) hB hx ht

end Kpz.Profile.UniformColour.Certificate
