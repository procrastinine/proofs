module

public import Squeezing.VelocityReadout
public import Squeezing.SpectrumSystem

@[expose] public section

/-!
# The spin readout for the physical qubit system

For the normalization A = (X+iY)/(mN), the observed transverse component
is Y(t)/(m t √N). Thus a bound on the initial second moment of Y/N
and preservation of invariant averages suffice for the readout formula.
-/

noncomputable section
namespace Squeezing.RotationSpectrum.Spin
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed Velocity Radius Filter
open scoped Topology

variable {N : ℕ} {H σ : Op N} {β χ m t D : ℝ}

theorem plane_imaginary (N : ℕ) (m : ℝ) :
    plane N m - star (plane N m) = ((((m*N:ℝ):ℂ)⁻¹)*(2*Complex.I)) • jy N := by
  rw [plane,star_const,bare_star,Complex.star_def,map_inv₀,Complex.conj_ofReal,bare]
  module

theorem plane_observed (H : Op N) (hn : 0 < N) (hm : 0 < m) (ht : 0 < t) :
    observed H (plane N m) (Real.sqrt N) t =
      (((m*t*Real.sqrt N:ℝ):ℂ)⁻¹) • translate H (jy N) t := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  rw [observed,←translate_star,←translate_sub,plane_imaginary,translate_smul,
    scalar_mul,scalar_mul]
  congr 1
  rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul]
  have hx : ((Real.sqrt N:ℝ):ℂ)^2 = (N:ℂ) := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt hp.le,Complex.ofReal_natCast]
  have hs : ((Real.sqrt N:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hv : (m:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hw : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [Complex.ofReal_natCast,←hx]
  field_simp
  linear_combination -Complex.I_sq

theorem plane_aligned (hσ : 0 ≤ σ) (hn : 0 < N) (hm : 0 < m)
    (hy : Ward.prepared σ (jy N) ≤ D*Real.sqrt N) :
    Ward.prepared σ (plane N m - star (plane N m)) ≤ (2*D/m)/Real.sqrt N := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  rw [plane_imaginary,prepared_smul hσ,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity),norm_mul,Complex.norm_I,mul_one,show ‖(2:ℂ)‖=2 by norm_num]
  refine (mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt hp.le,mul_comm]

namespace System

variable {s : System β χ m} {t : ℕ → ℝ} {σ : ∀ i, Op (s.f.sites i)}

theorem Order.path (h : s.Order) (ht : Tendsto t atTop atTop)
    (he : Tendsto (fun i => t i / Real.sqrt (s.f.sites i)) atTop (𝓝 0)) :
    ∃ k : ℕ, ∃ K : ℝ, OrderedPath atTop s.f.H (fun i => plane (s.f.sites i) m)
      (fun i => Real.sqrt (s.f.sites i)) t k K m⁻¹ β := by
  obtain ⟨k,K,_,hb⟩ := h.bounded
  refine ⟨k+1,K,s.f.hermitian,s.temp,fun i => Real.sqrt_pos.mpr (s.volume i),?_,?_,?_,?_,ht,he⟩
  · exact hb.mono fun _ hi => hi.grow (by omega) le_rfl le_rfl
  · refine Eventually.of_forall fun i => ?_
    rw [Real.sq_sqrt (s.volume i).le]
    exact (plane_local (s.sites i) s.signal).1.larger (by omega) le_rfl (s.volume i)
  · refine Eventually.of_forall fun i => ?_
    rw [Real.sq_sqrt (s.volume i).le]
    exact (plane_local (s.sites i) s.signal).2.larger (by omega) le_rfl (s.volume i)
  have hh := h.radius.sqrt
  rw [Real.sqrt_zero] at hh
  apply hh.congr
  intro i
  rw [←thermal_neg (s.f.hermitian i),neg_sub]
  rfl

theorem Order.readout (h : s.Order) (ht : Tendsto t atTop atTop)
    (he : Tendsto (fun i => t i / Real.sqrt (s.f.sites i)) atTop (𝓝 0))
    (hσ : ∀ i, 0 ≤ σ i)
    (hf : ∀ i T, Commute (jz (s.f.sites i)) T → mean (σ i) T = gibbs (s.f.H i) T β)
    (hy : ∀ᶠ i in atTop, Ward.prepared (σ i) (jy (s.f.sites i)) ≤ D*Real.sqrt (s.f.sites i)) :
    Tendsto (fun i => Ward.prepared (σ i)
      ((-Complex.I*((Real.sqrt (s.f.sites i)/t i:ℝ):ℂ)) • (s.transverse i).corrected.changeAt (t i) -
        (((m*t i*Real.sqrt (s.f.sites i):ℝ):ℂ)⁻¹) • translate (s.f.H i) (jy (s.f.sites i)) (t i)))
      atTop (𝓝 0) := by
  obtain ⟨k,K,p⟩ := h.path ht he
  have hs := p.readout (M:=2*D/m)
    (fun i => (s.transverse i).hQ) s.axial (fun i => Charged.one (raises _ _)) hσ hf
    (hy.mono fun i hi => plane_aligned (hσ i) (s.sites i) s.signal hi)
  refine hs.congr' (p.time.mono fun i hi => ?_)
  rw [jump_formula,plane_observed _ (s.sites i) s.signal hi]
  rfl

end System
end Squeezing.RotationSpectrum.Spin
