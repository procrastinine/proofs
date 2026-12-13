module

public import Squeezing.GraphEnergyGaussianSeedDisplacement

@[expose] public section

/-!
# Stability of the measured regression under time rescaling

A relative error tending to zero in the regression slope costs vanishing
noise, since the conserved spin has root mean square of order √N.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

variable {β χ m : ℝ} {s : Spin.System β χ m} {b t u : ℕ → ℝ}


theorem clock_trial {N : ℕ} (d m t χ : ℝ) {x : ℝ} (hx : 0 < x) :
    (((x⁻¹:ℝ):ℂ) • ((d:ℂ) • trial N (χ/(m*(t/x))))) +
      (((x⁻¹-1:ℝ):ℂ) • ((d:ℂ) • jz N)) = (d:ℂ) • trial N (χ/(m*t)) := by
  have hf : (x⁻¹:ℝ)*(χ/(m*(t/x))) = χ/(m*t) := by
    rw [←mul_div_assoc m,div_div_eq_mul_div,←mul_div_assoc,mul_comm χ,←mul_assoc,inv_mul_cancel₀ hx.ne',
      one_mul]
  have add (z : ℂ) (A B : Op N) : z • (A+B) = z • A + z • B := smul_add ..
  have sub (z w : ℂ) (A : Op N) : (z-w) • A = z • A - w • A := sub_smul z w A
  rw [smul_comm ((x⁻¹:ℝ):ℂ) (d:ℂ),smul_comm ((x⁻¹-1:ℝ):ℂ) (d:ℂ),←add]
  congr 1
  rw [Velocity.Pointer.trial,Velocity.Pointer.trial,GibbsSymmetry.scalar_sub,smul_smul,←Complex.ofReal_mul,hf,Complex.ofReal_sub,
    Complex.ofReal_one,sub,one_smul]
  abel

variable {σ : ∀ i, Op (s.f.sites i)}

theorem clock_regression (hb : Tendsto b atTop (𝓝 β)) (hσ : ∀ i, 0 ≤ σ i)
    (hz : ∃ C, ∀ᶠ i in atTop, prepared (σ i) (jz (s.f.sites i)) ≤ C*Real.sqrt (s.f.sites i))
    (hr : Tendsto (fun i => prepared (σ i) ((s.spacing.step i:ℂ) •
       trial (s.f.sites i) (χ/(m*(t i/(b i/β)))))) atTop (𝓝 0)) :
    Tendsto (fun i => prepared (σ i)
      ((s.spacing.step i:ℂ) • trial (s.f.sites i) (χ/(m*t i)))) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hz
  have hi := (ratio_one s.temp hb).inv₀ one_ne_zero
  rw [inv_one] at hi
  let y := fun i => (b i/β)⁻¹
  have h₁ : Tendsto (fun i => prepared (σ i) ((y i:ℂ) •
      ((s.spacing.step i:ℂ) • trial (s.f.sites i) (χ/(m*(t i/(b i/β))))))) atTop (𝓝 0) := by
    have ha := hi.abs.mul hr
    rw [mul_zero] at ha
    exact ha.congr fun i => by
      rw [prepared_smul (z:=(y i:ℂ)) (hσ i),Complex.norm_real,Real.norm_eq_abs]
  have h₂ : Tendsto (fun i => prepared (σ i) (((y i-1:ℝ):ℂ) •
      ((s.spacing.step i:ℂ) • jz (s.f.sites i)))) atTop (𝓝 0) := by
    have ha := (hi.sub_const 1).abs.mul_const C
    rw [sub_self,abs_zero,zero_mul] at ha
    refine squeeze_zero' (Eventually.of_forall fun _ => prepared_nonneg) ?_ ha
    filter_upwards [hC] with i hi
    rw [prepared_smul (hσ i),prepared_smul (hσ i),Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (s.spacing.pos _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    change (Real.sqrt (s.f.sites i))⁻¹*_ ≤ _
    rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr (s.volume _)),mul_comm]
    exact hi
  refine (add_limit (Eventually.of_forall hσ) h₁ h₂).congr' ?_
  filter_upwards [hb.eventually_const_lt s.temp] with i hi
  exact congrArg (prepared (σ i)) (clock_trial _ _ _ _ (div_pos hi s.temp))


end Squeezing.GraphEnergy.Gaussian
