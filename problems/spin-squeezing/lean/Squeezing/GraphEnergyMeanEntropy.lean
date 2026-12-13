module

public import Squeezing.GraphEnergyMeanBloch

@[expose] public section

/-!
# A sharp bound on the entropy at given Bloch radii

Use the Gibbs variational principle with a sum of commuting one-site
fields along the measured local means. The partition sum factorizes
exactly. A single common field coefficient suffices for the sharp
ferromagnetic pressure.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open GibbsSymmetry NormedSpace QuarticThermal.Distance
variable {N : ℕ} {σ A B D : Op N} {i j : Fin N}

theorem trace_identity (N : ℕ) : basisTrace (1:Op N) = (2:ℂ)^N := by
  simp [basisTrace,Exchange.Config]

theorem trace_negative (A : Op N) : basisTrace (-A) = -basisTrace A := by
  simp [basisTrace,PiLp.neg_apply,Finset.sum_neg_distrib]

theorem trace_anti (hb : B*B=1) (hab : A*B=-(B*A)) (hd : Commute B D) :
    basisTrace (A*D) = 0 := by
  have hh : basisTrace (A*D) = -basisTrace (A*D) := by
    calc
      _ = basisTrace (A*D*(B*B)) := by rw [hb,mul_one]
      _ = basisTrace (A*B*D*B) := by rw [←mul_assoc,mul_assoc A D,←hd.eq,←mul_assoc]
      _ = -basisTrace (B*(A*D*B)) := by rw [hab,neg_mul (B*A) D,neg_mul (B*A*D) B,trace_negative]; simp [mul_assoc]
      _ = -basisTrace (A*D) := by rw [cyclic B,mul_assoc _ B B,hb,mul_one]
  linear_combination (1/2:ℂ)*hh

theorem trace_aligned (σ : Op N) (hd : ∀ B, Commute (localOp B i) D) :
    basisTrace (aligned σ i * D) = 0 := by
  have hx := trace_anti (z_axis.square i) (zx_anti i) (hd Z)
  have hy := trace_anti (x_axis.square i) (xy_anti i) (hd X)
  have hz := trace_anti (y_axis.square i) (yz_anti i) (hd Y)
  simp only [aligned,atSite,add_mul,scalar_mul,trace_add,trace_smul,hx,hy,hz,mul_zero,add_zero]

theorem trace_insert (σ : Op N) (a : ℝ) (hd : ∀ B, Commute (localOp B i) D) :
    basisTrace (exp ((a:ℂ) • aligned σ i)*D) =
      (Real.cosh (a*radius σ i):ℂ) * basisTrace D := by
  have hs : (aligned σ i).toLinearMap.IsSymmetric := site_symm _ _ _ _
  rw [exp_line hs (aligned_square σ i) a,add_mul,scalar_mul,scalar_mul,
    one_mul,trace_add,trace_smul,trace_smul,trace_aligned σ hd,mul_zero,add_zero]

theorem trace_fields (σ : Op N) (a : ℝ) (s : Finset (Fin N)) :
    basisTrace (exp (∑ i ∈ s, (a:ℂ) • aligned σ i)) =
      (2:ℂ)^N * ∏ i ∈ s, (Real.cosh (a*radius σ i):ℂ) := by
  let +nondep : NormedAlgebra ℚ (Op N) := .restrictScalars ℚ ℂ (Op N)
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,exp_zero,trace_identity,Finset.prod_empty,mul_one]
  | @insert i s hi ih =>
    let G := ∑ j ∈ s, (a:ℂ) • aligned σ j
    have h₁ : Commute ((a:ℂ) • aligned σ i) G :=
      Commute.sum_right _ _ _ (fun j hj =>
        commute_scales (aligned_commutes σ (by rintro rfl; contradiction : i ≠ j)) _ _)
    have h₂ (B) : Commute (localOp B i) (exp G) :=
      (Commute.sum_right s (fun j => (a:ℂ) • aligned σ j) _ (fun j hj =>
        commute_scale (commutes_off B (by rintro rfl; contradiction : i ≠ j) _ _ _) _)).exp_right
    rw [Finset.sum_insert hi,exp_add_of_commute h₁,trace_insert σ a h₂,Finset.prod_insert hi]
    unfold G
    rw [ih,mul_left_comm]

def tilted (σ : Op N) (a : ℝ) := ∑ i, (a:ℂ) • aligned σ i

theorem tilted_symm (σ : Op N) (a : ℝ) :
    (tilted σ a).toLinearMap.IsSymmetric :=
  sum_symm fun i => scalar_symmetric
    (show (aligned σ i).toLinearMap.IsSymmetric from site_symm _ _ _ _) a

theorem tilted_mean (σ : Op N) (a : ℝ) : mean σ (tilted σ a) = a * intensity σ := by
  simp only [tilted,mean_sum,mean_scale,aligned_mean,intensity,Finset.mul_sum]

def sitePressure (a r : ℝ) := Real.log (2*Real.cosh (a*r))

theorem entropy_radii (d : Density σ) (a : ℝ) :
    d.entropy + a * intensity σ ≤ ∑ i, sitePressure a (radius σ i) := by
  obtain ⟨b,E,he⟩ := eigenbasis _ (tilted_symm σ a)
  let : NeZero (2^N) := ⟨by positivity⟩
  have hz : partition E (-1) = ∏ i, 2*Real.cosh (a*radius σ i) := by
    apply Complex.ofReal_injective
    rw [←Ward.gibbs_partition he,tilted,Finset.prod_mul_distrib]
    simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_neg,one_smul,trace_fields,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_ofNat,Complex.ofReal_prod]
  have hv := d.variational he (-1)
  rw [tilted_mean,hz,Real.log_prod (fun _ _ => (mul_pos (by norm_num) (Real.cosh_pos _)).ne')] at hv
  unfold sitePressure
  linarith only [hv]

end Squeezing.GraphEnergy.MeanField
