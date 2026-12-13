module

public import Squeezing.ProductEnergyTorque
public import Squeezing.GraphEnergyTorqueRotation
public import Squeezing.GraphCostPure

@[expose] public section

/-!
# A conserved charge and a quadratic reference

An observable of charge $m$ has a right frequency proportional to
$m(2Q+m)$ for a quadratic twist. The torque from a charge-preserving
perturbation has the same charge, so its squared amplitude is neutral.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open ChainOperators Conjecture GuardHilbert TowerIdentity Mixed Velocity GibbsSymmetry
open GraphEnergy

variable {N : ℕ} {σ η A H T Q L : Op N} {β l M C r W m a : ℝ}

def Charged (Q L : Op N) (m : ℝ) := ad Q L = (m:ℂ) • L

def frequency (N : ℕ) (a m : ℝ) : Op N :=
  ((a/(2*N):ℝ):ℂ) • ((m:ℂ) • (jz N+jz N+(m:ℂ) • (1 : Op N)))

namespace Charged

theorem perturb (h : Charged Q L m) (hc : Commute T Q) :
    Charged Q (comm T L) m := by
  change ad Q (T*L-L*T) = (m:ℂ) • (T*L-L*T)
  have he : ad Q T = 0 := sub_eq_zero.mpr hc.symm.eq
  rw [map_sub,ad_mul,ad_mul,h,he,zero_mul,mul_zero,zero_add,add_zero,
    mul_scalar,scalar_mul,scalar_sub]

theorem adjoint (h : Charged Q L m) (hQ : Q.toLinearMap.IsSymmetric) :
    Charged Q (star L) (-m) := by
  have hs : star Q = Q := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hQ
  change Q*L-L*Q = _ at h
  have he := congrArg star h
  rw [star_sub (Q*L) (L*Q),star_mul,star_mul,hs,star_smul,Complex.star_def,Complex.conj_ofReal] at he
  rw [Charged,ad_eq,Complex.ofReal_neg,neg_smul (m:ℂ) (star L),←he,neg_sub]

theorem neutral (h : Charged Q L m) (hQ : Q.toLinearMap.IsSymmetric) :
    Commute Q (star L*L) := by
  have he : ad Q (star L*L) = 0 := by
    rw [ad_mul,h,h.adjoint hQ,scalar_mul,mul_scalar,Complex.ofReal_neg,
      neg_smul (m:ℂ) (star L*L),neg_add_cancel]
  exact sub_eq_zero.mp he

theorem square (h : Charged Q L m) :
    comm (Q^2) L = L*((m:ℂ) • (Q+Q+(m:ℂ) • (1 : Op N))) := by
  have hu : Q*L = L*Q+(m:ℂ) • L := sub_eq_iff_eq_add'.mp h
  change Q^2*L-L*Q^2 = _
  have he : Q^2*L-L*Q^2 = Q*(Q*L-L*Q)+(Q*L-L*Q)*Q := by
    simp only [sq,mul_sub,sub_mul,mul_assoc]
    abel
  rw [he,show Q*L-L*Q = (m:ℂ) • L from h,mul_scalar,scalar_mul,hu,
    mul_scalar,mul_add,mul_add,mul_scalar,mul_one]
  module

theorem ideal (h : Charged (jz N) L m) (a : ℝ) :
    comm (GraphCost.ideal N a) L = L*frequency N a m := by
  change GraphCost.ideal N a * L - L * GraphCost.ideal N a = _
  rw [GraphCost.ideal,scalar_mul,mul_scalar,←scalar_sub,
    show (jz N)^2 * L - L * (jz N)^2 = _ from h.square,frequency,
    mul_scalar L _ ((a/(2*N):ℝ):ℂ)]

end Charged

theorem frequency_symmetric (N : ℕ) (a m : ℝ) :
    (frequency N a m).toLinearMap.IsSymmetric := by
  have hs : star (jz N) = jz N :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (GraphCost.axial_symmetric _)
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  change star (frequency N a m) = _
  rw [frequency,star_smul,star_smul,
    star_add (jz N+jz N) ((m:ℂ) • (1 : Op N)),star_add (jz N) (jz N),star_smul,hs,star_one]
  simp only [Complex.star_def,Complex.conj_ofReal]

theorem frequency_commute (hc : Commute (jz N) T) (a m : ℝ) :
    Commute (frequency N a m) T :=
  HybridQuench.commute_scalar (HybridQuench.commute_scalar
    ((hc.add_left hc).add_left (HybridQuench.commute_scalar (Commute.one_left _) _)) _) _

set_option maxHeartbeats 500000 in
theorem Frame.charged (d : Frame η A) (h : Agree (jz N) σ η) (hσ : 0 ≤ σ)
    (hH : H.toLinearMap.IsSymmetric) (hT : T.toLinearMap.IsSymmetric)
    (hc : Commute H (jz N)) (ht : Commute T (jz N))
    (hL : Charged (jz N) L m) (hi : comm H L = comm (GraphCost.ideal N a) L)
    (hβ : 0 ≤ β) (hl : β < l) (hm : Exponential (Pointer.base H β) T l M)
    (h₀ : D₂ η A (gibbsLog H β) ≤ C) (hr : 0 < r)
    (hw : Exponential (Pointer.base H β) (comm T L) r W) (t : ℝ) :
    rms σ (translate (H+T) L t-translate (GraphCost.ideal N a) L t) ≤
      torqueBound β l M C r W * |t| := by
  have hq := (hL.perturb ht).neutral (GraphCost.axial_symmetric N)
  have he : comm (H+T) L = L*frequency N a m + comm T L := by
    rw [←hL.ideal a,←hi]
    change (H+T)*L-L*(H+T) = H*L-L*H + (T*L-L*T)
    rw [add_mul,mul_add,add_sub_add_comm]
  exact compare_action hσ (hH.add hT) (GraphCost.ideal_symmetric N a)
    (frequency_symmetric N a m) (frequency_commute (hc.add_left ht).symm _ _).symm
    (frequency_commute (GraphCost.ideal_charge N a).symm _ _).symm he (hL.ideal a)
    (frequency_commute hq _ _) (d.torque h hH hT (hc.add_left ht) hq hβ hl hm h₀ hr hw) t

end Squeezing.ProductEnergy
