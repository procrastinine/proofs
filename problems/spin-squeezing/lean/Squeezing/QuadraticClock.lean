module

public import Squeezing.QuadraticOrder
public import Squeezing.Polarized

@[expose] public section

/-!
# Squeezing at an adjustable time

For a charge energy $a Q^2$, any gain scale $0<G≤N^{1/3}$ can be
selected by a clock of order $G/(aN)$. A zero of the bulk polarization
cannot occur at an earlier time.
-/
noncomputable section
namespace Squeezing
open ChainOperators Conjecture GuardHilbert ChargeTorque
open Filter
open scoped Topology

namespace Quadratic
open OAT CubicTime HybridProduct HybridMatch ThermalQuench

variable {N : ℕ} {K : Op N}

theorem pure_state (n : ℕ) (a t : ℝ) :
    Protection.schrodinger ((a:ℂ) • (jz (n+2))^2) t (plusX (n+2)) =
      SignedReadout.twisted (spins (n+2) 0) (t*a) := by
  let M : ℝ := ((n+2:ℕ):ℝ)
  have hm : 0 < M := by unfold M; positivity
  have hop : (a:ℂ) • (jz (n+2))^2 = HybridCasimir.twist (n+2) (a*M) := by
    unfold HybridCasimir.twist
    rw [show a*M/((n+2:ℕ):ℝ) = a from mul_div_cancel_right₀ a hm.ne']
  rw [hop,←Polarized.plus_product]
  apply PiLp.ext; intro x
  rw [oat_coord,show t*(a*M)/((n+2:ℕ):ℝ) = t*a by
    change t*(a*M)/M = t*a; field_simp]
  rfl

theorem positive_signs (n : ℕ) :
    (∑ i, sgn (spins (n+2) 0 i)) = 1 * particles n := by
  simp [spins,ThermalMatch.prefixSigns,sgn,particles]

theorem contrast_bound {n : ℕ} {K : Op (n+2)} (h : Rotational K)
    (hn : 64 ≤ n+2) {a t : ℝ} (h0 : 0 ≤ t*a) (ht : t*a ≤ angle n) :
    (particles n)^2/4 * (1-1/scale n) ≤
      (expval (jx (n+2)) (Protection.schrodinger (system K a) t (plusX (n+2))))^2 := by
  have hc := (HybridQuench.commute_scalar (h.z.pow_right 2).symm (a:ℂ)).symm
  rw [system,h.mean_x _ hc,pure_state,SignedReadout.signed_contrast,
    aggregate_contrast _ _ _ _ (positive_signs n),one_pow,one_mul]
  exact mul_le_mul_of_nonneg_left (contrast_interval n hn h0 ht) (by positivity)

theorem adjustable (h : Rotational K) (hN : 64 ≤ N)
    {a G : ℝ} (ha : 0 < a) (hg : 0 < G) (hs : G^3 ≤ N) :
    let ψ t := Protection.schrodinger (system K a) t (plusX N)
    ∃ t : ℝ, G ≤ a*N*t ∧ a*N*t ≤ Real.pi/2 * G ∧ 0 ≤ t ∧
      (∀ s, 0 ≤ s → s ≤ t →
        (N:ℝ)^2/4 * (1 - 1/(N:ℝ)^(1/3:ℝ)) ≤ (expval (jx N) (ψ s))^2) ∧
      squeezeWitness (ψ t) (3/G^2) := by
  obtain ⟨n,rfl⟩ : ∃ n, N=n+2 := ⟨N-2,by omega⟩
  have hp := size_pos n
  have hM : ((n+2:ℕ):ℝ) = particles n := by simp [particles]
  rw [hM] at hs
  have hG : G ≤ scale n := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by linarith [scale_ge n hN])
    rwa [scale_cube]
  let μ := Real.arcsin (G/particles n)
  have hμ : 0 ≤ μ := Real.arcsin_nonneg.mpr (div_nonneg hg.le hp.le)
  have hq := scale_ge n hN
  have hq' : 0 < scale n := by linarith
  have hh : G/particles n ≤ 1/scale n^2 := calc
    _ ≤ scale n/particles n := div_le_div_of_nonneg_right hG hp.le
    _ = _ := by rw [←scale_cube]; field_simp
  have ht : μ ≤ angle n := Real.arcsin_le_arcsin hh
  have hsin : Real.sin μ = G/particles n :=
    Real.sin_arcsin (by linarith [div_nonneg hg.le hp.le])
      (hh.trans ((div_le_iff₀ (by positivity : 0 < scale n^2)).2 (by nlinarith)))
  have hS : particles n * Real.sin μ = G := by rw [hsin]; field_simp
  have hcos : 0 ≤ Real.cos μ := by rw [show μ = Real.arcsin (G/particles n) from rfl,Real.cos_arcsin]; positivity
  have htime : a*((n+2:ℕ):ℝ)*(μ/a) = particles n * μ := by rw [hM]; field_simp
  refine ⟨μ/a, ?_, ?_,div_nonneg hμ ha.le,?_,?_⟩
  · rw [htime]
    exact hS.symm.le.trans (mul_le_mul_of_nonneg_left (Real.sin_le hμ) hp.le)
  · rw [htime]
    have h1 := mul_le_mul_of_nonneg_left
      (Real.mul_le_sin hμ (Real.arcsin_le_pi_div_two _)) Real.pi_pos.le
    rw [show Real.pi*(2/Real.pi*μ)=2*μ by field_simp] at h1
    linarith only [mul_le_mul_of_nonneg_left h1 hp.le,
      congrArg (Real.pi * ·) hS]
  · intro s hs0 hst
    have hsμ : s*a ≤ angle n := ((le_div_iff₀ ha).mp hst).trans ht
    rw [hM]
    exact contrast_bound h hN (mul_nonneg hs0 ha.le) hsμ
  · have hc := (HybridQuench.commute_scalar (h.z.pow_right 2).symm (a:ℂ)).symm
    change squeezeWitness (Protection.schrodinger (system K a) _ _) _
    rw [system,h.witness _ hc,pure_state,div_mul_cancel₀ _ ha.ne']
    apply SignedReadout.witness_of_bound n _ _ 1
    · rw [aggregate_contrast _ _ _ _ (positive_signs n),one_pow,one_mul]
      linarith only [(at_angle n hN hμ ht hcos).1]
    · simpa only [one_pow,one_mul] using!
        ratio_at_angle n hN _ zero_lt_one le_rfl (positive_signs n) hμ ht hcos hS hg

end Quadratic
end Squeezing
