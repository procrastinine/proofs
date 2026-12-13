module

public import Squeezing.WeightedPair

@[expose] public section

/-!
# Exact reduction of measurement disturbance to one double commutator
-/

noncomputable section
namespace Squeezing.WeightedTorque
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
variable {N : ℕ} {σ L R A B G T D : Op N} {x s t b z C K : ℝ}


theorem scalar_right (A B : Op N) (s : ℂ) : A*(s • B) = s • (A*B) :=
  ContinuousLinearMap.ext fun x => A.map_smul s (B x)

theorem scalar_left (A B : Op N) (s : ℂ) : (s • A)*B = s • (A*B) :=
  rfl

theorem expand_double (T G B : Op N) :
    B*comm T (comm T G)*B =
      (B*T*T)*G*B + B*G*(T*(T*B)) - ((B*T)*G*(T*B) + (B*T)*G*(T*B)) := by
  change B*(T*(T*G-G*T)-(T*G-G*T)*T)*B = _
  simp only [sub_mul,mul_sub,mul_assoc]
  abel

theorem balance (Y X G : Op N) :
    (1-Y)*G*Y + Y*G*(1-Y) - (X*G*X+X*G*X) =
      (1-Y)*G + G*(1-Y) - ((1-Y+X)*G*(1-Y+X) + (1-Y-X)*G*(1-Y-X)) := by
  simp only [sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,mul_assoc]
  abel

namespace Spectrum
variable (a : Spectrum T)

theorem even_times (hs : 0 < s) : a.E s*T = (s:ℂ) • a.O s :=
  (a.commute_id (even s)).symm.eq.trans (a.times_even hs)

theorem odd_times (hs : 0 < s) : a.O s*T = (s:ℂ) • a.H s :=
  (a.commute_id (odd s)).symm.eq.trans (a.times_odd hs)

theorem disturbance (hs : 0 < s) (G : Op N) :
    a.E s*comm T (comm T G)*a.E s =
      ((s^2:ℝ):ℂ) • (a.H s*G+G*a.H s -
      (a.plus s*G*a.plus s + a.minus s*G*a.minus s)) := by
  rw [expand_double,a.even_times hs,a.times_even hs,scalar_left,scalar_right,
    a.odd_times hs,a.times_odd hs]
  rw [Complex.ofReal_pow,sq]
  simp only [scalar_left,scalar_right,smul_smul]
  rw [←smul_add ((s:ℂ)*s) (a.H s*G*a.E s) (a.E s*G*a.H s),
    ←smul_add ((s:ℂ)*s) (a.O s*G*a.O s) (a.O s*G*a.O s),
    ←smul_sub ((s:ℂ)*s) (a.H s*G*a.E s+a.E s*G*a.H s) (a.O s*G*a.O s+a.O s*G*a.O s)]
  apply congrArg (fun z : Op N => ((s:ℂ)*(s:ℂ)) • z)
  rw [plus,minus,a.complement]
  exact balance _ _ _

end Spectrum

theorem swap_mean (a : Frame σ L) (ha : A.toLinearMap.IsSymmetric)
    (hb : B.toLinearMap.IsSymmetric) : mean σ (A*B) = mean σ (B*A) := by
  rw [a.diagonal,a.diagonal]
  refine Finset.sum_congr rfl fun i _ => congrArg (a.p i * ·) ?_
  let v := a.basis i
  change (⟪v,A (B v)⟫_ℂ).re = (⟪v,B (A v)⟫_ℂ).re
  rw [←show ⟪A v,B v⟫_ℂ = ⟪v,A (B v)⟫_ℂ from ha _ _,
    ←show ⟪B v,A v⟫_ℂ = ⟪v,B (A v)⟫_ℂ from hb _ _]
  exact inner_re_symm (𝕜:=ℂ) _ _

end Squeezing.WeightedTorque
