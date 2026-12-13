module

public import Squeezing.GraphEnergyVolumeEnergy

@[expose] public section

/-!
# Reading a planar coordinate on a block of sites

For a product trial, centered records have zero cross covariance on
distinct sites. Measuring an axis on at least one third of the sites
thus gives a bounded mean-square error in the rescaled coordinate.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Volume
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace
open Finset

open Exchange ThermalQuench GraphDynamics GibbsSymmetry
variable {N : ℕ} {x y p β J Jz : ℝ} {A : Single} {i j : Fin N}
variable {P : Mat N}
variable {r : ℝ} {b : OrthonormalBasis (Config N) ℂ (Space N)}


variable {e : OrthonormalBasis (Config N) ℂ (Space N)} {S : Finset (Fin N)}

def Reads (e : OrthonormalBasis (Config N) ℂ (Space N)) (A : Single) (S : Finset (Fin N)) :=
  ∀ z, ∀ i ∈ S, localOp A i (e z) = (sgn (z i):ℂ) • e z

def residual (A : Single) (v : ℝ) (i : Fin N) := localOp A i - (v:ℂ) • (1:Op N)

theorem Reads.residual_level (he : Reads e A S) (v : ℝ) (z : Config N) (hi : i ∈ S) :
    residual A v i (e z) = ((sgn (z i)-v:ℝ):ℂ) • e z := by
  rw [residual,sub_apply,smul_apply,one_apply_eq_self,he z i hi,←sub_smul,Complex.ofReal_sub]

theorem Tilted.residual_pair (hb : Tilted b x y) (hp : |p| < 1) (hA : Axis A)
    (ha : Projection x y A r) (i j : Fin N) :
    mean (trial b p) (residual A (r*p) i * residual A (r*p) j) ≤
      if i=j then 1 else 0 := by
  rw [residual,residual,sub_mul,mul_sub,scalar_mul,one_mul,mul_scalar,mul_one,
    mean_sub,mean_sub,mean_scale,mean_scale,mean_sub,mean_scale,
    hb.single hp ha,hb.single hp ha,mean_one (trialFrame b hp).trace]
  by_cases h : i=j
  · subst j
    rw [hA.square,mean_one (trialFrame b hp).trace,ite_eq_left rfl]
    nlinarith only [sq_nonneg (r*p)]
  rw [hb.pair hp ha h,ite_eq_right h]
  exact le_of_eq (by ring)

theorem Tilted.record_pair (hb : Tilted b x y) (hp : |p| < 1) (hA : Axis A)
    (ha : Projection x y A r) (he : Reads e A S) (hi : i ∈ S) (hj : j ∈ S) :
    (∑ z, expval (trial b p) (e z)*((sgn (z i)-r*p)*(sgn (z j)-r*p))) ≤
      if i=j then 1 else 0 := by
  apply le_trans _ (hb.residual_pair hp hA ha i j)
  rw [Density.mean_eigen e (e:=fun z => (sgn (z i)-r*p)*(sgn (z j)-r*p))]
  · intro z
    rw [mul_apply_eq_comp,he.residual_level _ _ hj,map_smul,he.residual_level _ _ hi,
      smul_smul,Complex.ofReal_mul,mul_comm]

theorem Tilted.record_spread (hb : Tilted b x y) (hp : |p| < 1) (hA : Axis A)
    (ha : Projection x y A r) (he : Reads e A S) :
    (∑ z, expval (trial b p) (e z)*(∑ i ∈ S, (sgn (z i)-r*p))^2) ≤ S.card := by
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply le_trans _ (show (∑ _i ∈ S, (1:ℝ)) = S.card by simp).le
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm]
  apply (sum_le_sum (s:=S) fun _ hj => hb.record_pair hp hA ha he hj hi).trans
  simp [hi]

def record (S : Finset (Fin N)) (z : Config N) :=
  Real.sqrt N / S.card * ∑ i ∈ S, sgn (z i)

theorem record_error (hS : 0 < S.card) (q : ℝ) (z : Config N) :
    (record S z - Real.sqrt N * q)^2 =
      (N:ℝ) / (S.card:ℝ)^2 * (∑ i ∈ S, (sgn (z i)-q))^2 := by
  rw [record,sum_sub_distrib,sum_const,nsmul_eq_mul,
    show (N:ℝ) / (S.card:ℝ)^2 = (Real.sqrt N/S.card)^2 by
      rw [div_pow,Real.sq_sqrt (by positivity)],←mul_pow]
  congr 1
  field_simp

theorem Tilted.record_error (hb : Tilted b x y) (hp : |p| < 1) (hA : Axis A)
    (ha : Projection x y A r) (he : Reads e A S) (hn : 0 < N) (hS : N ≤ 3*S.card) :
    (∑ z, expval (trial b p) (e z)*(record S z - Real.sqrt N * (r*p))^2) ≤ 3 := by
  have hS' : 0 < S.card := by omega
  simp only [Volume.record_error hS',mul_left_comm (expval _ _) ((N:ℝ)/(S.card:ℝ)^2),←mul_sum]
  apply (mul_le_mul_of_nonneg_left (hb.record_spread hp hA ha he)
    (by positivity : (0:ℝ) ≤ (N:ℝ)/(S.card:ℝ)^2)).trans
  field_simp
  rw [mul_comm]
  exact_mod_cast hS

end Squeezing.GraphEnergy.Volume
