import Kpz.ThermalTransport.Volume
import Kpz.ThermalTransport.Charge

/-!
# Time-integrated Gibbs covariances

For a finite open chain the charge lost by the left half is exactly
the integrated current through the middle bond. Its Gibbs variance is
a double integral of the stationary current correlation. The same
identity holds in the completed equilibrium space, so convergence of
the current correlations can be used before taking the long-time limit.
-/

noncomputable section

open Filter Matrix MeasureTheory Kpz.Setting Kpz.Singlet Kpz.ThermalState
open scoped Topology InnerProductSpace Matrix.Norms.Frobenius

namespace Kpz.ThermalTransport

/-- Integrate the stationary kernel on a square of side t. -/
def squareIntegral (c : ℝ → ℝ) (t : ℝ) :=
  ∫ u in (0:ℝ)..t, ∫ v in (0:ℝ)..t, c (u-v)

theorem squareIntegral_tendsto {c : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {B : ℝ}
    (hc : ∀ n, Continuous (c n)) (h : ∀ t, Tendsto (fun n => c n t) atTop (𝓝 (f t)))
    (hb : ∀ᶠ n in atTop, ∀ t, ‖c n t‖ ≤ B) (t : ℝ) :
    Tendsto (fun n => squareIntegral (c n) t) atTop (𝓝 (squareIntegral f t)) := by
  have hi (n : ℕ) : Continuous fun u => ∫ v in (0:ℝ)..t, c n (u-v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u v => c n (u-v)) ((hc n).comp (continuous_fst.sub continuous_snd)) _ _
  unfold squareIntegral
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B*|t-0|)
    (Eventually.of_forall fun n => (hi n).aestronglyMeasurable) ?_ intervalIntegrable_const ?_
  · filter_upwards [hb] with n hn
    exact ae_of_all _ fun u _ => intervalIntegral.norm_integral_le_of_norm_le_const
      (fun v _ => hn (u-v))
  · refine ae_of_all _ fun u _ => ?_
    exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall fun n => ((hc n).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (hb.mono fun _ hn => ae_of_all _ fun v _ => hn (u-v))
      intervalIntegrable_const (ae_of_all _ fun v _ => h (u-v))

private theorem integrated_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (K : E → E → ℝ) (hs : ∀ a b, K a b = K b a)
    (hl : ∀ a, ∃ L : E →L[ℝ] ℝ, ∀ b, K a b = L b)
    {f : ℝ → E} (hf : Continuous f) {c : ℝ → ℝ}
    (hc : ∀ v u, K (f v) (f u) = c (u-v)) (t : ℝ) :
    K (∫ u in (0:ℝ)..t, f u) (∫ u in (0:ℝ)..t, f u) = squareIntegral c t := by
  have h (a : E) : K a (∫ u in (0:ℝ)..t, f u) = ∫ u in (0:ℝ)..t, K a (f u) := by
    obtain ⟨L,e⟩ := hl a
    simp_rw [e]
    exact (L.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)).symm
  rw [h]
  have e (u : ℝ) : K (∫ v in (0:ℝ)..t, f v) (f u) = ∫ v in (0:ℝ)..t, c (u-v) := by
    rw [hs,h]
    simp_rw [fun v => hs (f u) (f v),hc]
  simp_rw [e]
  rfl

section Finite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H Q : Matrix ι ι ℂ) (β : ℝ)

private theorem integrated_current (t : ℝ) :
    ∫ u in (0:ℝ)..t, evo H u (ThermalState.current H Q) = Q - evo H t Q := by
  have hc : Continuous fun u => evo H u (ThermalState.current H Q) := continuous_iff_continuousAt.mpr
    fun u => (hasDerivAt_evo H _ u).continuousAt
  have h (u : ℝ) : HasDerivAt (fun v => -(evo H v Q)) (evo H u (ThermalState.current H Q)) u := by
    rw [ThermalState.current,evo_neg]
    exact (hasDerivAt_evo H Q u).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h u)
    (hc.intervalIntegrable 0 t),evo_zero_time,sub_neg_eq_add,add_comm,sub_eq_add_neg]

/-- The second moment of the Hermitian transfer observable. The Gibbs
energy defaults to the generator of time evolution. -/
def transferVariance (t : ℝ) (G : Matrix ι ι ℂ := H) :=
  let D := Q - evo H t Q
  (gibbs G β (Dᴴ * D)).re

theorem transferVariance_integral_of_commute {D : Matrix ι ι ℂ}
    (hH : Hᴴ = H) (hD : Dᴴ = D) (hC : Commute D H) (t : ℝ) :
    transferVariance H Q β t D =
      squareIntegral (fun u => (covariance D (ThermalState.current H Q) (evo H u (ThermalState.current H Q)) β).re) t := by
  let K (A B : Matrix ι ι ℂ) := (covariance D A B β).re
  have hs (A B : Matrix ι ι ℂ) : K A B = K B A := by
    unfold K
    rw [← covariance_conj D A B β hD,Complex.conj_re]
  have hl (A : Matrix ι ι ℂ) : ∃ L : Matrix ι ι ℂ →L[ℝ] ℝ, ∀ B, K A B = L B := by
    let L : Matrix ι ι ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun B => K B A
        map_add' := fun B C => by simp only [K,covariance_add,Complex.add_re]
        map_smul' := fun z B => by
          simp only [K,← Complex.coe_smul,covariance_smul,Complex.conj_ofReal,
            Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,RingHom.id_apply,smul_eq_mul] }
    exact ⟨L.toContinuousLinearMap,fun B => hs A B⟩
  let J := ThermalState.current H Q
  have hc : Continuous fun u => evo H u J := continuous_iff_continuousAt.mpr
    fun u => (hasDerivAt_evo H _ u).continuousAt
  have he (v u : ℝ) : K (evo H v J) (evo H u J) = (covariance D J (evo H (u-v) J) β).re := by
    unfold K
    rw [← covariance_evo _ _ _ _ hH hC (-v),evo_evo,evo_evo,neg_add_cancel,
      evo_zero_time,sub_eq_neg_add]
  have hi := integrated_form K hs hl hc
    (c := fun u => (covariance D J (evo H u J) β).re) he t
  unfold J at hi
  rw [integrated_current] at hi
  rw [← hi]
  unfold K transferVariance covariance connected
  have hz : gibbs D β (Q - evo H t Q) = 0 := by rw [gibbs_sub,gibbs_evo _ _ _ hC,sub_self]
  simp only [hz,mul_zero,sub_zero]

theorem transferVariance_integral (hH : Hᴴ = H) (t : ℝ) :
    transferVariance H Q β t =
      squareIntegral (fun u => (covariance H (ThermalState.current H Q) (evo H u (ThermalState.current H Q)) β).re) t :=
  transferVariance_integral_of_commute H Q β hH hH (Commute.refl _) t

end Finite

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : Equilibrium H}

/-- Common to a thermal chain and every one of its momentum spaces. -/
theorem integrated_kernel {V : ℝ → H →L[ℂ] H} (hV : Inputs.UGroup V) (x : H) (t : ℝ) :
    ‖∫ u in (0:ℝ)..t, V u x‖^2 =
      squareIntegral (fun u => (⟪x,V u x⟫_ℂ).re) t := by
  let K (a b : H) := (⟪a,b⟫_ℂ).re
  have hs (a b : H) : K a b = K b a := by
    unfold K
    rw [← inner_conj_symm,Complex.conj_re]
  have hl (a : H) : ∃ L : H →L[ℝ] ℝ, ∀ b, K a b = L b :=
    ⟨Complex.reCLM.comp ((innerSL ℂ a).restrictScalars ℝ),fun _ => rfl⟩
  have he (v u : ℝ) : K (V v x) (V u x) = (⟪x,V (u-v) x⟫_ℂ).re := by
    unfold K
    rw [← ContinuousLinearMap.adjoint_inner_right,hV.adj,sub_eq_neg_add,hV.add]
    rfl
  have hi := integrated_form K hs hl (hV.cont x)
    (c := fun u => (⟪x,V u x⟫_ℂ).re) he t
  rw [← hi]
  unfold K
  rw [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow,Complex.ofReal_re]

theorem Charge.transfer_integral (A : Charge E) (t : ℝ) :
    ‖A.dynamics.transfer t‖^2 =
      squareIntegral (fun u => (⟪A.j,E.U u A.j⟫_ℂ).re) t :=
  integrated_kernel E.group A.j t

end Kpz.ThermalTransport
