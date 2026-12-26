import Kpz.ThermalTransport.Approximation

/-!
# Plancherel for thermal observables

Exponential clustering makes the local covariance a convergent Fourier
series, so integration recovers the physical norm. A finite linear
combination of translates acts by multiplication by the corresponding
trigonometric polynomial.
-/

noncomputable section

open Filter MeasureTheory Set Kpz.Setting
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}

/-- The polynomial for an arbitrary test on an interval of length N. -/
def multiplier (c : ℕ → ℂ) (N : ℕ) (k : ℝ) :=
  ∑ n ∈ Finset.range N, c n * conj (ph k n)

theorem continuous_multiplier (c : ℕ → ℂ) (N : ℕ) :
    Continuous (multiplier c N) :=
  continuous_finsetSum _ (fun n _ => continuous_const.mul (continuous_ph n).star)

theorem multiplier_bound (c : ℕ → ℂ) (N : ℕ) (k : ℝ) :
    ‖multiplier c N k‖ ≤ ∑ i ∈ Finset.range N, ‖c i‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  simp [norm_ph]

theorem integral_multiplier (c : ℕ → ℂ) (N : ℕ) :
    ∫ k in Ioc (0:ℝ) (2*Real.pi), ‖multiplier c N k‖^2 =
      2*Real.pi * ∑ i ∈ Finset.range N, ‖c i‖^2 := by
  have h := Equilibrium.integral_fourier_sum (fun i => conj (c i)) N 0
  have he (k : ℝ) : ‖multiplier c N k‖ = ‖∑ i ∈ Finset.range N, ph k i • conj (c i)‖ := by
    rw [← Complex.norm_conj (multiplier c N k)]
    simp only [multiplier,map_sum,map_mul,starRingEnd_self_apply,smul_eq_mul,mul_comm]
  simp_rw [he]
  simpa only [zero_add,intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*Real.pi),
    Complex.norm_conj] using h

namespace GibbsLimit

variable {f : Yangian.One d} (G : GibbsLimit η β f)

theorem continuous_momentum_sq (a : Loc d) :
    Continuous (fun k => ‖(G.momentum k).embed a‖^2) := by
  have hc := (G.equilibrium.continuous_phi (G.embed_local a) (G.embed_local a) 0).norm
  simpa only [← G.momentum_inner,inner_self_eq_norm_sq_to_K,norm_pow,
    RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] using hc

/-- The momentum norm of a local observable has the prescribed mean
square for the original centered Gibbs state. -/
theorem integral_momentum (a : Loc d) :
    ∫ k in Ioc (0:ℝ) (2*Real.pi), ‖(G.momentum k).embed a‖^2 =
      2*Real.pi * ‖G.form.embed a‖^2 := by
  have hs : Summable fun m => ‖G.Q a (translate m a)‖ := by
    simpa only [norm_mul,norm_ph,one_mul] using (G.pairing_summable 0 a a).norm
  have ht : HasSum (fun m : ℤ =>
      ∫ k in (0:ℝ)..2*Real.pi, ph k m * G.Q a (translate m a))
      (∫ k in (0:ℝ)..2*Real.pi, G.pairing k a a) := by
    exact intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun m k => ph k m * G.Q a (translate m a)) (fun m _ => ‖G.Q a (translate m a)‖)
      (fun m => ((continuous_ph m).mul continuous_const).aestronglyMeasurable)
      (fun m => ae_of_all _ fun k _ => by rw [norm_mul,norm_ph,one_mul])
      (ae_of_all _ fun _ _ => hs) intervalIntegrable_const
      (ae_of_all _ fun k _ => (G.pairing_summable k a a).hasSum)
  have eq (k : ℝ) : ((‖(G.momentum k).embed a‖^2:ℝ):ℂ) = G.pairing k a a := by
    rw [G.pairing_eq,← G.momentum_inner,inner_self_eq_norm_sq_to_K]; norm_cast
  have hi (m : ℤ) : ∫ k in (0:ℝ)..2*Real.pi, ph k m =
      if m = 0 then ((2*Real.pi:ℝ):ℂ) else 0 := by
    simpa only [zero_add] using Equilibrium.integral_phase 0 m
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*Real.pi),
    ← intervalIntegral.integral_ofReal]
  simp_rw [eq]
  rw [← ht.tsum_eq,tsum_eq_single 0]
  · rw [intervalIntegral.integral_mul_const,hi,ite_eq_left rfl,translate_zero,
      ← G.inner_embed,inner_self_eq_norm_sq_to_K]
    rw [Complex.ofReal_mul _ (_^2), Complex.ofReal_pow]; rfl
  · intro m hm
    rw [intervalIntegral.integral_mul_const,hi,ite_eq_right hm,zero_mul]

/-- Plancherel applied to a finite linear combination of translates. -/
theorem integral_translates (a : Loc d) (c : ℕ → ℂ) (N : ℕ) :
    ∫ k in Ioc (0:ℝ) (2*Real.pi), ‖multiplier c N k‖^2 * ‖(G.momentum k).embed a‖^2 =
      2*Real.pi * ‖∑ n ∈ Finset.range N, c n • G.form.T n (G.form.embed a)‖^2 := by
  let b := ∑ n ∈ Finset.range N, c n • translate n a
  have e (k : ℝ) : (G.momentum k).embed b = multiplier c N k • (G.momentum k).embed a := by
    simp only [b,multiplier,map_sum,map_smul,G.momentum_translate,Finset.sum_smul,mul_smul]
  have h := G.integral_momentum b
  simp_rw [e,norm_smul,mul_pow] at h
  simpa only [b,map_sum,map_smul,G.form.T_embed] using h

end GibbsLimit
end Kpz.ThermalTransport
