module

public import Squeezing.Correspondence
public import Squeezing.QuarticThermal

@[expose] public section

/-!
# Energy units for a sequence of finite quench experiments

When the matching inverse temperatures are in a compact positive interval,
one can choose a converging subsequence. In the corresponding units the
temperature is exactly fixed, and the change in units tends to the identity.
All thermal and dynamical quantities below transform by equalities.
-/

noncomputable section
namespace Squeezing
open ChainOperators Conjecture GuardHilbert Filter
open scoped InnerProductSpace Topology

/-- Gibbs energy equals the energy of the fully polarized product at
every size, with no energy-density tolerance. -/
def exactMatch (f : Family) (β : ℝ) : Prop :=
  ∀ k, gibbs (f.H k) (f.H k) β = expval (f.H k) (plusX (f.sites k))

namespace EnergyScale
variable {N : ℕ}

theorem thermal (H A : Op N) (β s : ℝ) :
    gibbs ((s:ℂ) • H) A β = gibbs H A (β*s) := by
  have he : (-β:ℂ) • ((s:ℂ) • H) = (-((β*s:ℝ):ℂ)) • H := by
    apply ContinuousLinearMap.ext; intro v
    change (-β:ℂ) • ((s:ℂ) • H v) = -((β*s:ℝ):ℂ) • H v
    rw [smul_smul,neg_mul,Complex.ofReal_mul]
  simp only [gibbs,he]

theorem evolution (H : Op N) (t s : ℝ) :
    Protection.schrodinger ((s:ℂ) • H) t = Protection.schrodinger H (t*s) := by
  have hh : Protection.generator ((s:ℂ) • H) = s • Protection.generator H := by
    apply ContinuousLinearMap.ext; intro v
    change (-Complex.I) • ((s:ℂ) • H v) = s • ((-Complex.I) • H v)
    rw [Complex.coe_smul,smul_comm]
  rw [Protection.schrodinger,Protection.schrodinger,hh,Protection.flow,Protection.flow,
    smul_smul]

def rescale (f : Family) (φ : ℕ → ℕ) (hφ : StrictMono φ) (s : ℕ → ℝ) :
    Family where
  sites k := f.sites (φ k)
  growing := f.growing.comp hφ.tendsto_atTop
  H k := ((s k):ℂ) • f.H (φ k)
  hermitian k u v := by
    change ⟪((s k):ℂ) • f.H (φ k) u,v⟫_ℂ = ⟪u,((s k):ℂ) • f.H (φ k) v⟫_ℂ
    rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,f.hermitian]

theorem axial_vanishes (f : Family) (β : ℝ) {C D : ℝ}
    (h : ∀ k, gibbs (f.H k) ((jz (f.sites k))^2) β ≤
      C*(f.sites k:ℝ)*Real.sqrt (f.sites k) + D) :
    Tendsto (fun k => gibbs (f.H k) ((jz (f.sites k))^2) β /
      (f.sites k:ℝ)^2) atTop (𝓝 0) := by
  have hn : Tendsto (fun k => (f.sites k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp f.growing
  have ht := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hn)).const_mul C
  have hu := (tendsto_inv_atTop_zero.comp (Quadratic.size_square f)).const_mul D
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h:=fun k => C*(Real.sqrt (f.sites k))⁻¹ + D*((f.sites k:ℝ)^2)⁻¹)
    tendsto_const_nhds (by simpa only [Function.comp_def,mul_zero,add_zero] using! ht.add hu)
  · exact Eventually.of_forall fun k =>
      div_nonneg (ChargeTorque.axial_nonneg _ (f.hermitian k) _) (sq_nonneg _)
  · filter_upwards [hn.eventually (eventually_gt_atTop 0)] with k hk
    apply (div_le_div_of_nonneg_right (h k) (sq_nonneg _)).trans
    exact le_of_eq (by field_simp; linear_combination C*(f.sites k:ℝ) * Real.sq_sqrt hk.le)

/-- An exact fixed-temperature family along a subsequence. The source
volumes and the multiplicative change to the Hamiltonians are explicit
in the conclusion. -/
theorem matched_subsequence (f : Family) (β : ℕ → ℝ) {b B c C D : ℝ}
    (hb : 0 < b) (hc : 0 < c) (ht : ∀ k, β k ∈ Set.Icc b B)
    (hz : chargeInvariant f)
    (he : ∀ k, gibbs (f.H k) (f.H k) (β k) = expval (f.H k) (plusX (f.sites k)))
    (hp : ∀ k, c*(f.sites k:ℝ)^2 ≤
      gibbs (f.H k) ((jx (f.sites k))^2+(jy (f.sites k))^2) (β k))
    (hq : ∀ k, gibbs (f.H k) ((jz (f.sites k))^2) (β k) ≤
      C*(f.sites k:ℝ)*Real.sqrt (f.sites k) + D) :
    ∃ β₀ ∈ Set.Icc b B, ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (s : ℕ → ℝ),
      Tendsto s atTop (𝓝 1) ∧ (∀ k, 0 < s k) ∧ (∀ k, β₀*s k = β (φ k)) ∧
      let g := rescale f φ hφ s
      chargeInvariant g ∧ exactMatch g β₀ ∧ ordered g β₀ := by
  obtain ⟨β₀,hβ,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq ht
  let s k := β (φ k)/β₀
  have h0 := hb.trans_le hβ.1
  have heq k : β₀*s k = β (φ k) := mul_div_cancel₀ _ h0.ne'
  refine ⟨β₀,hβ,φ,hφ,s,?_,fun k => div_pos (hb.trans_le (ht _).1) h0,heq,
    fun k => HybridQuench.commute_scalar (hz _) _,?_,⟨⟨c,hc,?_⟩,?_⟩⟩
  · simpa only [Function.comp_def,div_self h0.ne'] using!
      hlim.div_const β₀
  · intro k
    simp only [rescale,GibbsSymmetry.gibbs_smul,thermal,heq,he]
    exact (CollectiveTraces.expval_rsmul (s k) _ _).symm
  · apply Eventually.of_forall; intro k
    simp only [rescale,thermal,heq]
    exact hp _
  · apply axial_vanishes (C:=C) (D:=D)
    intro k
    simp only [rescale,thermal,heq]
    exact hq _

end EnergyScale
end Squeezing
