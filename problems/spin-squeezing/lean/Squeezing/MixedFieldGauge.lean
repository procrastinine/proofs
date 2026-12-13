module

public import Squeezing.MixedStrobe

@[expose] public section

/-!
# Gauge multiplication in the projected Gaussian Hilbert space

The constant function represents the prepared field vector when the
Gaussian probability is used as the reference measure. Multiplication
by a spin-dependent phase is an actual unitary of this infinite
dimensional space.
-/

noncomputable section
namespace Squeezing.Mixed

open ChainOperators Exchange MeasureTheory
open scoped InnerProductSpace

variable {r N : ℕ}

def fieldVacuum (r N : ℕ) : FieldL2 r N :=
  (memLp_const (p:=2) (μ:=projected r N vacuum) (1:ℂ)).toLp _

theorem fieldVacuum_apply (r N : ℕ) : ∀ᵐ u ∂projected r N vacuum, fieldVacuum r N u = 1 :=
  (memLp_const (p:=2) (μ:=projected r N vacuum) (1:ℂ)).coeFn_toLp

theorem fieldVacuum_norm (r N : ℕ) : ‖fieldVacuum r N‖ = 1 := by
  have hi : ⟪fieldVacuum r N,fieldVacuum r N⟫_ℂ = 1 := by
    rw [L2.inner_def]
    have he : (fun u => ⟪fieldVacuum r N u,fieldVacuum r N u⟫_ℂ) =ᵐ[projected r N vacuum]
        (fun _ => (1:ℂ)) := by
      filter_upwards [fieldVacuum_apply r N] with u hu
      simp [hu]
    rw [integral_congr_ae he]
    simp
  have hn := @norm_sq_eq_re_inner ℂ (FieldL2 r N) _ _ _ (fieldVacuum r N)
  change ‖fieldVacuum r N‖^2 = (⟪fieldVacuum r N,fieldVacuum r N⟫_ℂ).re at hn
  rw [hi,Complex.one_re] at hn
  nlinarith only [hn,norm_nonneg (fieldVacuum r N)]

theorem phase_mem (i : Fin r) (g : ℝ) (x : Config N) (f : FieldL2 r N) :
    MemLp (fun u => phase g (u i) x * f u) 2 (projected r N vacuum) := by
  have hc : Continuous (fun u : Field r N => phase g (u i) x) := by
    unfold phase coupling
    fun_prop
  apply (Lp.memLp f).mono (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  exact Filter.Eventually.of_forall fun _ => by rw [Pi.mul_apply,norm_mul,phase_norm,one_mul]

def multiplyPhase (i : Fin r) (g : ℝ) (x : Config N) (f : FieldL2 r N) : FieldL2 r N :=
  (phase_mem i g x f).toLp _

theorem multiplyPhase_apply (i : Fin r) (g : ℝ) (x : Config N) (f : FieldL2 r N) :
    ∀ᵐ u ∂projected r N vacuum, multiplyPhase i g x f u = phase g (u i) x * f u :=
  (phase_mem i g x f).coeFn_toLp

theorem multiplyPhase_norm (i : Fin r) (g : ℝ) (x : Config N) (f : FieldL2 r N) :
    ‖multiplyPhase i g x f‖ = ‖f‖ := by
  have h : ∀ᵐ u ∂projected r N vacuum, ‖multiplyPhase i g x f u‖ = ‖f u‖ := by
    filter_upwards [multiplyPhase_apply i g x f] with u hu
    rw [hu,norm_mul,phase_norm,one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ hu => hu.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ hu => hu.ge))

theorem phase_inverse (i : Fin r) (g : ℝ) (x : Config N) (f : FieldL2 r N) :
    multiplyPhase i (-g) x (multiplyPhase i g x f) = f := by
  apply Lp.ext
  filter_upwards [multiplyPhase_apply i (-g) x (multiplyPhase i g x f),
    multiplyPhase_apply i g x f] with u hu hv
  rw [hu,hv,←mul_assoc,phase_neg,Complex.star_def,←Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq,phase_norm]
  norm_num

def fieldGauge (i : Fin r) (g : ℝ) (x : Config N) : FieldL2 r N ≃ₗᵢ[ℂ] FieldL2 r N where
  toFun := multiplyPhase i g x
  invFun := multiplyPhase i (-g) x
  left_inv := phase_inverse i g x
  right_inv f := by simpa only [neg_neg] using phase_inverse i (-g) x f
  map_add' f h := by
    apply Lp.ext
    filter_upwards [multiplyPhase_apply i g x (f+h),Lp.coeFn_add f h,
      Lp.coeFn_add (multiplyPhase i g x f) (multiplyPhase i g x h),
      multiplyPhase_apply i g x f,multiplyPhase_apply i g x h] with u hu he hs hf hh
    rw [hu,he,hs,Pi.add_apply,Pi.add_apply,hf,hh,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [multiplyPhase_apply i g x (c • f),Lp.coeFn_smul c f,
      Lp.coeFn_smul c (multiplyPhase i g x f),multiplyPhase_apply i g x f] with u hu he hs hf
    rw [RingHom.id_apply,hu,he,hs,Pi.smul_apply,Pi.smul_apply,hf,smul_eq_mul,smul_eq_mul]
    ring
  norm_map' := multiplyPhase_norm i g x

theorem fieldGauge_apply (i : Fin r) (g : ℝ) (x : Config N) (f : FieldL2 r N) :
    ∀ᵐ u ∂projected r N vacuum, fieldGauge i g x f u = phase g (u i) x * f u :=
  multiplyPhase_apply i g x f

theorem fieldGauge_inverse (i : Fin r) (g : ℝ) (x : Config N) (f : FieldL2 r N) :
    ∀ᵐ u ∂projected r N vacuum, (fieldGauge i g x).symm f u = phase (-g) (u i) x * f u :=
  multiplyPhase_apply i (-g) x f

end Squeezing.Mixed
