import Kpz.ThermalCurrent.RescaledFamily
import Kpz.Yangian.Automatic
import Kpz.Yangian.Families

/-!
# A single passing interaction suffices on a fixed physical site

For an invariant bond the Yangian test in one nonzero direction
determines the interaction up to a real scalar shift. Comparison
with one known solution on the same representation therefore
transfers the thermal family and the complete transport laws.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian Kpz.ThermalRegister
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {N d : ℕ} {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
  [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {F : LaxData S ι}
  {a z : ℝ} {v y : Fin N → ℝ}

variable {k : Two d} {x : Fin N → ℝ} {σ : ℝ}

theorem ThermalFamily.of_test (hf : ThermalFamily F)
    (hy : y ≠ 0) (ht : Test S.V S.h (2/F.κX) (S.V.act y))
    (hh : kᴴ = k) (hi : Invariant S.V k)
    (hx : x ≠ 0) (hσ : σ ≠ 0) (hk : Test S.V k σ (S.V.act x)) :
    ∃ E : LaxData (hk.setting S.two_le hh hi hx hσ) ι,
      ThermalFamily E ∧ 2/E.κX = σ := by
  have hτ : 2/F.κX ≠ 0 := div_ne_zero (by norm_num) hf.coupling
  let a := σ/(2/F.κX)
  have ha : a ≠ 0 := div_ne_zero hσ hτ
  obtain ⟨z,hz⟩ := (ht.classify S.h_inv hy hτ hi hx).mp hk
  have hre : (z.re:ℂ) = z := by
    have : NeZero d := ⟨by have := S.two_le; omega⟩
    rw [hz,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,S.h_herm,
      Complex.star_def,Complex.conj_ofReal,conjTranspose_one] at hh
    exact Complex.conj_eq_iff_re.mp (smul_left_injective ℂ
      (one_ne_zero : (1 : Two d) ≠ 0) (add_left_cancel hh))
  have he : hk.setting S.two_le hh hi hx hσ = Affine.model S a z.re ha := by
    have hk' : k = (a:ℂ) • S.h + (z.re:ℂ) • 1 := by rw [hre]; exact hz
    clear hz
    subst k
    rfl
  rw [he]
  refine ⟨Affine.data F a z.re ha,hf.rescale a z.re ha,?_⟩
  change 2/(a⁻¹ * F.κX) = σ
  rw [div_mul_eq_div_div_swap,div_inv_eq_mul,mul_comm]
  exact div_mul_cancel₀ σ hτ

variable [NeZero d] [∀ j, Nonempty (ι j)] {η : Bond d}

/-- The tested direction for the new bond can differ both from the
reference direction and from the spin whose transport is measured. -/
theorem ThermalFamily.transport_of_test (hf : ThermalFamily F)
    (hy : y ≠ 0) (ht : Test S.V S.h (2/F.κX) (S.V.act y))
    (he : η.h = toCfg k) (hi : Invariant S.V k) (hx : x ≠ 0)
    (hσ : σ ≠ 0) (hk : Test S.V k σ (S.V.act x)) (hv : S.V.act v ≠ 0)
    (β : ℝ) : ThreeHalves η (S.V.act v) β := by
  have hh : kᴴ = k := by
    apply (Matrix.reindexAlgEquiv ℂ ℂ (cfgEquiv d)).injective
    change toCfg kᴴ = toCfg k
    rw [← toCfg_conjTranspose,← he,η.herm]
  obtain ⟨E,hE,he'⟩ := hf.of_test hy ht hh hi hx hσ hk
  have ht' : Test S.V k (2/E.κX) (S.V.act x) := by rw [he']; exact hk
  exact lax_transport he hE hx ht' hv β

/-- Testing on the generators implies invariance. -/
theorem ThermalFamily.transport_of_tests (hf : ThermalFamily F)
    (hy : y ≠ 0) (ht : Test S.V S.h (2/F.κX) (S.V.act y))
    (he : η.h = toCfg k) (hσ : σ ≠ 0) (hk : ∀ b, Test S.V k σ (S.V.T b))
    (hv : S.V.act v ≠ 0) (β : ℝ) : ThreeHalves η (S.V.act v) β := by
  let b : Fin N := ⟨0,S.N_pos⟩
  have hx : Pi.single b (1:ℝ) ≠ (0 : Fin N → ℝ) := by
    intro h
    simpa using congrFun h b
  exact hf.transport_of_test hy ht he (invariant_of_tests S.cV_pos.ne' hk)
    hx hσ (by rw [Rep.act_single]; exact hk b) hv β

/-- Rescaling the Hamiltonian by either sign and shifting its zero
of energy preserve the exponents at every finite temperature. -/
theorem ThermalFamily.affine_transport (hf : ThermalFamily F)
    (hy : y ≠ 0) (ht : Test S.V S.h (2/F.κX) (S.V.act y))
    (he : η.h = toCfg ((a:ℂ) • S.h + (z:ℂ) • 1)) (ha : a ≠ 0)
    (hv : S.V.act v ≠ 0) (β : ℝ) : ThreeHalves η (S.V.act v) β := by
  apply lax_transport he (hf.rescale a z ha) hy _ hv β
  change Test S.V _ (2/(a⁻¹ * F.κX)) _
  rw [div_mul_eq_div_div_swap,div_inv_eq_mul,mul_comm]
  exact ht.affine a z

end Kpz.ThermalCurrent
