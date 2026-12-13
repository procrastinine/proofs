module

public import Squeezing.DiagonalPressureTest
public import Squeezing.ProductEnergyGibbs

@[expose] public section

/-!
# From diagonal tests to Gibbs probabilities
-/

noncomputable section
namespace Squeezing.DiagonalPressure
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity GibbsSymmetry Ward
open scoped InnerProductSpace
variable {N : ℕ} {ρ σ A B D : Op N} {p q x s : ℝ}

open Velocity.Pointer QuarticThermal.Distance NormedSpace
variable {C E T : Op N} {k : ℝ}

theorem unit (A : Op N) : (-(((-1:ℝ)):ℂ)) • A = A := by
  apply ContinuousLinearMap.ext
  intro v
  simp

theorem log_density (A : Op N) :
    gibbsLog A (-1) = A - (logZ A (-1):ℂ) • (1:Op N) := by rw [gibbsLog,unit]

theorem circle (ha : A.toLinearMap.IsSymmetric) (T : Op N) :
    mean (base A (-1)) (A*T) = mean (base A (-1)) (T*A) := by
  have h : Commute (exp A) A := (Commute.refl A).exp_left
  rw [base_mean ha,base_mean ha,gibbs,gibbs,unit,←mul_assoc,h.eq,cyclic _ T]
  rw [←mul_assoc,cyclic _ (exp A)]

theorem weight (ha : A.toLinearMap.IsSymmetric) (T : Op N) :
    mean (base A (-1)) T * Real.exp (logZ A (-1)) = mean (exp A) T := by
  obtain ⟨b,E,he⟩ := eigenbasis _ ha
  have h := gibbs_partition he (-1)
  rw [unit] at h
  let : NeZero (2^N) := ⟨by positivity⟩
  rw [base_mean ha,gibbs,unit,h,Complex.div_ofReal_re,logZ_eq he,
    Real.exp_log (partition_pos E _),div_mul_cancel₀ _ (partition_pos _ _).ne']
  rfl

theorem claim (ha : A.toLinearMap.IsSymmetric) (hb : B.toLinearMap.IsSymmetric)
    (hc : C.toLinearMap.IsSymmetric)
    (hD : D = exp (((1/2:ℝ):ℂ) • C))
    (h : -k*mean (base A (-1)) (D^2) ≤
      mean (base A (-1)) (D*B*D) - mean (base A (-1)) (D^2*A) -
        mean (base A (-1)) (D^2*C)) :
    mean (exp A) (exp C) ≤ Real.exp (logZ B (-1)+k) := by
  obtain ⟨e,x,he⟩ := eigenbasis C hc
  let a := gibbsFrame (H:=A) ha (-1)
  let b := gibbsFrame (H:=B) hb (-1)
  let d := fun i => Real.exp ((1/2:ℝ)*x i)
  have hd : ∀ i, D (e i) = (d i : ℂ) • e i := by
    intro i
    rw [hD,exp_eigen _ _ (((1/2:ℝ):ℂ)*(x i:ℂ)) (by rw [smul_apply,he,smul_smul])]
    rw [←Complex.ofReal_mul,←Complex.ofReal_exp]
  have hs (i) : d i ^ 2 = Real.exp (x i) := by
    rw [sq]
    unfold d
    rw [←Real.exp_add,show (1/2:ℝ)*x i+1/2*x i=x i by ring]
  have hc' : spectral e (fun i => Real.log ((d i)^2)) = C := by
    apply on_basis e
    intro i
    rw [spectral_level,he,hs,Real.log_exp]
  have hm : D^2 = exp C := by
    apply on_basis e
    intro i
    rw [sq,mul_apply_eq_comp,hd,map_smul,hd,smul_smul,←sq,←Complex.ofReal_pow,hs,
      exp_eigen _ _ _ (he i),Complex.ofReal_exp]
  let p := mean (base A (-1)) (D^2)
  have hp : 0 < p := by
    have hel : ∀ i, (D^2) (e i) = ((d i^2:ℝ):ℂ) • e i :=
      fun i => by rw [sq,mul_apply_eq_comp,hd,map_smul,hd,smul_smul,←sq,Complex.ofReal_pow]
    let : NeZero (2^N) := ⟨by positivity⟩
    unfold p
    rw [Density.mean_eigen e hel]
    exact Finset.sum_pos (fun i _ => mul_pos (pos e i a) (by rw [hs]; exact Real.exp_pos _))
      Finset.univ_nonempty
  have hu := tested a b e d hd
  rw [hc',log_density,log_density,mul_sub,sub_mul,mul_scalar,mul_one,scalar_mul,
    mul_sub,mul_scalar,mul_one,mean_sub,mean_sub,mean_scale,mean_scale,←sq] at hu
  have hg : Real.log p ≤ (logZ B (-1)+k)-logZ A (-1) := by
    rw [←mul_le_mul_iff_right₀ hp]
    unfold p
    linarith only [hu,h]
  rw [←hm,←weight ha]
  exact (le_div_iff₀ (Real.exp_pos _)).mp (by
    rw [←Real.exp_sub]
    exact (Real.log_le_iff_le_exp hp).mp hg)

end Squeezing.DiagonalPressure
