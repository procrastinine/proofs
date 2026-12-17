import Kpz.ModeExclusion.BlockFourier
import Kpz.Profile.WaveVariance

/-!
# Spin blocks at a fixed macroscopic lag

Convergence of the spin response at each momentum suffices. The
integrable squared chord allows the microscopic scale to tend to
infinity while every observation block is held fixed.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}

open Real MeasureTheory Kpz.Profile Kpz.Transport Kpz.Profile.UniformColour
open Kpz.Profile.UniformColour.Certificate Kpz.Profile.UniformColour.Certificate.Clock
open scoped ENNReal

variable {G : ℝ → ℝ}

lemma scaled_lag (h : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {t : ℝ} (ht' : 0 ≤ t) (p : ℝ) :
    Tendsto (fun N : ℝ => chargeCos q (p/N^2) (N^3*t)) atTop
      (𝓝 (response G (p*t^(2/3:ℝ)))) := by
  rcases ht'.eq_or_lt with he|ht'
  · subst t
    simp only [mul_zero,Nonlinear.chargeCos_initial hh h0 ht,
      Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0),response,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,zero_mul,sub_zero]
    exact tendsto_const_nhds
  have hx : Tendsto (fun N : ℝ => N*t^(1/3:ℝ)) atTop atTop :=
    Tendsto.atTop_mul_const (by positivity) tendsto_id
  refine ((h.response_tendsto hd hh h0 ht (p*t^(2/3:ℝ))).comp hx).congr' ?_
  filter_upwards with N
  rw [Function.comp_apply,mul_pow,scale_square ht',mul_pow,scale_cube ht',
    mul_div_mul_right _ _ (by positivity)]

lemma smeared_limit (h : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) {t : ℝ} (ht' : 0 ≤ t) (x : ℝ) :
    Tendsto (fun N : ℝ => cosineIncrement (fun p =>
      cos (x*p) * chargeCos q (p/N^2) (N^3*t)) 1) atTop
      (𝓝 (cosineIncrement (fun p => cos (x*p) * response G (p*t^(2/3:ℝ))) 1)) := by
  apply cosineIncrement_tendsto
  · refine .of_forall fun N => Continuous.measurable ?_
    exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      ((chargeCos_continuous hd hh h0 ht _).comp (continuous_id.div_const _))
  · refine .of_forall fun N p => ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans
      (chargeCos_bounds hd hh h0 ht _ _)
  · exact .of_forall fun p => (scaled_lag h hd hh h0 ht ht' p).const_mul _

theorem blockCorr_limit (h : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hn : chi q = 1) (t i j : ℕ) :
    Tendsto (fun N => blockCorr q N t i j) atTop (𝓝 (smeared G t i j)) := by
  have he := smeared_limit h hd hh h0 ht (Nat.cast_nonneg t) ((i:ℝ)-j)
  rw [unit_kernel (fun p => response G (p*(t:ℝ)^(2/3:ℝ)))] at he
  refine (he.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  exact (block_fourier hh h0 ht hn hN t i j).symm

theorem corrGrid_limit (h : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hn : chi q = 1) (t M : ℕ) :
    Tendsto (fun N => corrGrid q N t M) atTop
      (𝓝 ((M:ℝ)⁻¹ * ∑ i ∈ range M, ∑ j ∈ range M, (smeared G t i j)^2)) :=
  Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (blockCorr_limit h hd hh h0 ht hn t i j).pow 2)

theorem smeared_zero (G : ℝ → ℝ) (i j : ℕ) :
    smeared G 0 i j = if i = j then 1 else 0 := by
  have he (p : ℝ) : response G (p*(↑(0:ℕ):ℝ)^(2/3:ℝ)) = 1 := by
    simp [response,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]
  unfold smeared
  rw [← unit_kernel]
  simp only [he,mul_one,mul_comm ((i:ℝ)-j),cosine_tent,Clock.tent,abs_one]
  split_ifs with h
  · simp [h]
  · have hl : 1 ≤ |(i:ℝ)-j| := by
      rcases lt_or_gt_of_ne h with hij|hij
      · have hr : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
        linarith [neg_le_abs ((i:ℝ)-j)]
      · have hr : (j:ℝ)+1 ≤ i := by exact_mod_cast hij
        linarith [le_abs_self ((i:ℝ)-j)]
    exact max_eq_right (sub_nonpos.mpr hl)

end Kpz.ModeExclusion.Microscopic
