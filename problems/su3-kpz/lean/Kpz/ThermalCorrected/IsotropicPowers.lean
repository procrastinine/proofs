import Kpz.ThermalCorrected.IsotropicWave
import Kpz.ThermalRegister.ChargeSpectra

/-!
# The same exponents in every spin direction

A common scalar factor in the two-point function disappears on
division by susceptibility. Equality of the resulting spin spectra
also fixes the current spectra, including at zero momentum.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.Yangian.Corrected

variable {S : Cartesian (One d)} {q p z : One d} {v : Fin 3 → ℝ}
    {i j : Fin n}

open Kpz.ThermalCurrent

theorem spectrum_of_multiple {H L : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {E : Equilibrium H} {F : Equilibrium L} (A : Charge E) (D : Charge F)
    {u : ℝ} (hu : u ≠ 0)
    (h : ∀ t x, A.correlation.C t x = u * D.correlation.C t x) :
    A.spectrum.symm = D.spectrum.symm := by
  have he : A.correlation.χ = u * D.correlation.χ := by
    unfold Correlation.χ
    simp only [h,tsum_mul_left]
  refine Spectrum.eq_of_spin ?_ A.symm_current_continuous D.symm_current_continuous
  ext1 k
  apply Measure.ext_of_charFun
  ext1 t
  rw [A.fourier,D.fourier,he,Complex.ofReal_mul]
  simp_rw [h,Complex.ofReal_mul,mul_left_comm (ph k _) (u:ℂ),tsum_mul_left]
  rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hu)]

namespace Isotropic

variable (h : Isotropic η S)
include h

theorem in_box_direction {n : ℕ} {D : Obs d (edges n+1)}
    (hD : ∀ a, Commute D (∑ j, loc j (S a))) (β t : ℝ) (x : ℤ)
    (hn : x.natAbs ≤ n) (v : Fin 3 → ℝ) :
    let F (q : One d) := (gibbs D β (loc (middle n).castSucc q *
      evo (chainH η n) t (inBox n 0 (translate x (spinDensity q))))).re
    lengthSq v * F (S 2) = F (component S v) := by
  dsimp only
  obtain ⟨i,hi',hi⟩ := inBox_spin_at (component S v) x n hn
  obtain ⟨j,hj,hj'⟩ := inBox_spin_at (S 2) x n hn
  have hij : i = j := by
    unfold offset at hi' hj
    omega
  subst j
  rw [hi,hj']
  exact (Complex.re_ofReal_mul _ _).symm.trans
    (congrArg Complex.re (h.component_pair_of_commute hD (middle n).castSucc i β t v).symm)

theorem component_correlation (hv : component S v ≠ 0) (β t : ℝ) (x : ℤ) :
    let A := thermalCharge η β (component S v) (h.component_conserved v) (h.component_trace v) hv
    let D := thermalCharge η β (S 2) (h.conserves 2) (h.basis_trace 2) (h.basis_nonzero hv)
    A.correlation.C t x = lengthSq v * D.correlation.C t x := by
  let G := GibbsLimit.canonical η β
  have h₁ := G.finiteSpin_limit _ (h.component_conserved v)
    (G.susceptibility_positive _ (h.component_trace v) hv)
    (h.component_herm v) (fun n => h.component_zero v β _ _) t x
  have h₂ := G.finiteSpin_limit _ (h.conserves 2)
    (G.susceptibility_positive _ (h.basis_trace 2) (h.basis_nonzero hv))
    (h.herm 2) (fun n => h.basis_zero 2 β _ _) t x
  refine tendsto_nhds_unique h₁ ((h₂.const_mul (lengthSq v)).congr' ?_)
  filter_upwards [eventually_ge_atTop x.natAbs] with n hn
  exact h.in_box_direction (fun a => η.HZ_comm_total (h.conserves a) 0 _) β t x hn v

theorem component_spectrum (hv : component S v ≠ 0) (β : ℝ) :
    (thermalCharge η β (component S v) (h.component_conserved v) (h.component_trace v) hv).spectrum.symm =
      (thermalCharge η β (S 2) (h.conserves 2) (h.basis_trace 2)
        (h.basis_nonzero hv)).spectrum.symm :=
  spectrum_of_multiple _ _ (length_pos hv).ne' (h.component_correlation hv β)

theorem upper (hs : SmallWaves η (S 2) β) (hv : component S v ≠ 0) :
    UpperArc (thermalCharge η β (component S v) (h.component_conserved v)
      (h.component_trace v) hv).spectrum.symm.currentMass := by
  rw [h.component_spectrum hv β]
  exact hs.upper (h.conserves 2) (h.basis_trace 2) (h.basis_nonzero hv) (h.herm 2)

theorem threeHalves (hs : SmallWaves η (S 2) β) (hl : LargeWaves η (S 2) β)
    (hv : component S v ≠ 0) : ThreeHalves η (component S v) β := by
  apply threeHalves_of_arcs (h.component_conserved v) (h.component_trace v) hv
    (h.component_herm v) (h.component_zero v β)
  rw [h.component_spectrum hv β]
  let G := GibbsLimit.canonical η β
  have hp := G.susceptibility_positive _ (h.basis_trace 2) (h.basis_nonzero hv)
  exact (hl.response G (h.conserves 2) hp (h.herm 2)).arcs
    (hs.erasure G (h.conserves 2) hp (h.herm 2))

end Isotropic
end Kpz.ThermalTransport.FiniteRow
