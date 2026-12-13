module

public import Squeezing.WardPreparedMean
public import Squeezing.VelocityReplace
public import Squeezing.VelocitySpinReadout

@[expose] public section

/-!
# The mean spin remains macroscopic before the rotation scale

The estimate is uniform on a time interval centered at zero. It applies
also to bounded times. Neither transition concentration nor a dynamical
equilibration hypothesis is required.
-/

noncomputable section
namespace Squeezing
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed MixedNoise RotationSpectrum RotationSpectrum.Radius Filter
open scoped Topology InnerProductSpace

variable {N k : ℕ} {H Q σ A S : Op N} {β K C R D m : ℝ}

theorem Ward.mean_star (h : 0 ≤ σ) (A : Op N) :
    mean σ (star A) = mean σ A := by
  let b := EuclideanSpace.basisFun (Exchange.Config N) ℂ
  have hs : star σ = σ := (ContinuousLinearMap.nonneg_iff_isPositive.mp h).isSelfAdjoint
  have he : star A*σ = star (σ*A) := by rw [star_mul,hs]
  rw [mean,cyclic,he,trace_basis _ b,mean,trace_basis _ b,Complex.re_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    ←inner_conj_symm (𝕜:=ℂ) ((σ*A) (b i)) (b i),Complex.conj_re]

namespace Velocity

theorem mean_bound (h : H.toLinearMap.IsSymmetric) (hc : Commute H Q)
    (hq : Q.toLinearMap.IsSymmetric) (ha : Charged Q A 1)
    (hσ : 0 ≤ σ) (ht : basisTrace σ = 1)
    (hf : ∀ T, Commute Q T → mean σ T = gibbs H T β)
    (w : Absolute A S) (hal : Ward.prepared σ (A-S) ≤ D/R)
    (e : Expansion H k K (K*N))
    (a : Average A k C (R^2)) (b : Average (star A) k C (R^2))
    (hβ : 0 < β) (hr : 0 < R) (t : ℝ) :
    |mean σ (translate H A t) - 1| ≤
      speedCost k K (2*C) β * |t| / R + D/R + thermal H (1-star A*A) β := by
  have hm : Ward.prepared σ (translate H A t-A) ≤ speedCost k K (2*C) β * |t| / R := by
    rw [((ha.translate h hc t).sub ha).fixed hq hf]
    simpa only [translate_zero,sub_zero] using! motion h e a b hr hβ 0 t
  have hs := Charged.zero.mpr (w.commute (ha.invariant hq))
  have he : translate H A t-1 = (translate H A t-A)+(A-S)+(S-1) := by abel
  rw [←mean_one ht]
  refine (prepared_change hσ ht).trans ?_
  rw [he]
  refine (prepared_add hσ).trans (add_le_add
    ((prepared_add hσ).trans (add_le_add hm hal)) ?_)
  rw [(hs.sub (Charged.identity Q)).fixed hq hf]
  exact w.thermal_distance h

end Velocity

namespace RotationSpectrum.Spin
open Velocity

theorem plane_real (N : ℕ) (m : ℝ) :
    plane N m + star (plane N m) = ((2/(m*N):ℝ):ℂ) • jx N := by
  rw [plane,star_const,bare_star,Complex.star_def,map_inv₀,Complex.conj_ofReal,bare,
    Complex.ofReal_div,Complex.ofReal_ofNat,div_eq_mul_inv]
  module

theorem mean_plane (hσ : 0 ≤ σ) (hm : 0 < m) (t : ℝ) (H : Op N) :
    mean σ (translate H (jx N) t)/N = m*mean σ (translate H (plane N m) t) := by
  have ha (X Y : Op N) : translate H (X+Y) t = translate H X t + translate H Y t := by
    rw [translate,mul_add,add_mul,translate,translate]
  have hh := congrArg (fun X => mean σ (translate H X t)) (plane_real N m)
  rw [ha,translate_star,mean_add,Ward.mean_star hσ,translate_smul,mean_scale] at hh
  rw [div_mul_eq_mul_div,show ∀ a b : ℝ, a/(m*b) = (a/b)/m by intros;ring,
    eq_div_iff hm.ne',mul_div_assoc] at hh
  linarith only [hh]

namespace System

variable {χ : ℝ} {s : System β χ m} {T : ℕ → ℝ} {σ S : ∀ i, Op (s.f.sites i)}

theorem Order.uniform_contrast (h : s.Order)
    (he : Tendsto (fun i => T i / Real.sqrt (s.f.sites i)) atTop (𝓝 0))
    (hσ : ∀ i, 0 ≤ σ i) (ht : ∀ i, basisTrace (σ i) = 1)
    (hf : ∀ i U, Commute (jz (s.f.sites i)) U → mean (σ i) U = gibbs (s.f.H i) U β)
    (w : ∀ i, Absolute (plane (s.f.sites i) m) (S i))
    (hal : ∀ᶠ i in atTop, Ward.prepared (σ i) (plane (s.f.sites i) m-S i) ≤
      D / Real.sqrt (s.f.sites i)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ T i →
      |mean (σ i) (translate (s.f.H i) (jx (s.f.sites i)) t)/(s.f.sites i:ℝ) - m| < ε := by
  obtain ⟨k,K,_,hb⟩ := h.bounded
  let C := speedCost (k+1) K (2*m⁻¹) β
  have hr : Tendsto (fun i => thermal (s.f.H i)
      (1-star (plane (s.f.sites i) m)*plane (s.f.sites i) m) β) atTop (𝓝 0) := by
    have hh := h.radius.sqrt
    rw [Real.sqrt_zero] at hh
    apply hh.congr
    intro i
    rw [←thermal_neg (s.f.hermitian i),neg_sub]
    rfl
  have hh := (((he.const_mul C).add (s.spacing.small.const_mul D)).add hr).const_mul m
  rw [mul_zero,mul_zero,add_zero,add_zero,mul_zero] at hh
  intro ε hε
  filter_upwards [hh.eventually_lt_const hε,hal,hb] with i hi ai ei
  intro t hx
  have hp := Real.sqrt_pos.mpr (s.volume i)
  obtain ⟨a,b⟩ := plane_local (s.sites i) s.signal
  rw [←Real.sq_sqrt (s.volume i).le] at a b
  have a' := a.larger (l:=k+1) (by omega) le_rfl (sq_pos_of_pos hp)
  have b' := b.larger (l:=k+1) (by omega) le_rfl (sq_pos_of_pos hp)
  have e' := ei.grow (l:=k+1) (by omega) le_rfl le_rfl
  have hc : 0 ≤ C := (complex_speed (s.f.hermitian i) e' a' b' hp s.temp t).positive
  have hv := mean_bound (s.f.hermitian i) (s.axial i) (s.transverse i).hQ
    (Charged.one (raises _ _)) (hσ i) (ht i) (hf i) (w i) ai e' a' b' s.temp hp t
  rw [mean_plane (hσ i) s.signal,←mul_sub_one,abs_mul,abs_of_pos s.signal]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hv.trans ?_) s.signal.le) hi
  refine add_le_add_left (add_le_add ?_ ?_) _
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx hp.le) hc
  exact (div_eq_mul_inv _ _).le

theorem Order.replace (h : s.Order) (ht : Tendsto T atTop atTop)
    (he : Tendsto (fun i => T i / Real.sqrt (s.f.sites i)) atTop (𝓝 0))
    (hσ : ∀ i, 0 ≤ σ i)
    (hf : ∀ i U, Commute (jz (s.f.sites i)) U → mean (σ i) U = gibbs (s.f.H i) U β)
    (w : ∀ i, Absolute (plane (s.f.sites i) m) (S i))
    (hal : ∀ᶠ i in atTop, Ward.prepared (σ i) (star (plane (s.f.sites i) m)-S i) ≤
      D / Real.sqrt (s.f.sites i)) :
    Tendsto (fun i =>
      let A := (s.transverse i).corrected
      let F := (-Complex.I*((Real.sqrt (s.f.sites i)/T i:ℝ):ℂ)) • A.changeAt (T i)
      Ward.prepared (σ i) (star A.A*F-F)) atTop (𝓝 0) := by
  obtain ⟨k,K,p⟩ := h.path ht he
  have hs := p.replace (fun i => (s.transverse i).hQ) s.axial
    (fun i => Charged.one (raises _ _)) hσ hf w hal
  apply hs.congr
  intro i
  rw [jump_formula]
  rfl

end System
end RotationSpectrum.Spin
end Squeezing
