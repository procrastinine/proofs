import Kpz.YangianCorrected.RegisterSymbol
import Kpz.YangianCorrected.LocalTest

/-!
# The first logarithmic terms for actual spin charges on an interval
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected
open Axis

open PowerSeries Complex
namespace Cartesian.Family
open Kpz.Yangian.Corrected.Symmetric
variable {ι α : Type} [Fintype α] [DecidableEq α] {F : Family ι (Mat α)}
    {t : Finset ι} {r m n s : ℕ}

def corrected (F : Family ι (Mat α)) (t : Finset ι) (m n : ℕ) :=
  F.Z m n (F.active t m n) (fun _ => 1)

lemma parameter_eq (F : Family ι (Mat α)) (t : Finset ι) (m n : ℕ) :
    F.encoded.parameter m n (F.active t m n) (fun _ => 1) =
      -double (F.corrected t m n) := by
  have u : ∀ X Y : Cartesian (Mat α), double (X+Y) = double X + double Y := doubleHom.map_add
  simp only [corrected,Z,Chain.parameter,one_smul,u,double_pairs,double_sum]
  rfl

lemma basis_Q (F : Family ι (Mat α)) (m n : ℕ) :
    basis (Q F.S m n) = total F.encoded.site m n := by
  rw [Q,basis_sum]
  rfl

theorem total_cartesian (F : Family ι (Mat α)) (hm : m ≤ n) :
    Vector (Q F.S m n) (Q F.S m n) := by
  apply Vector.of_basis
  rw [basis_Q]
  exact F.encoded.spin_total hm

theorem corrected_vector (F : Family ι (Mat α)) (t : Finset ι) (hm : m ≤ n) :
    Vector (Q F.S m n) (F.corrected t m n) := by
  have he : double (F.corrected t m n) = F.encoded.charge m n (F.active t m n) := by
    have hh := F.parameter_eq t m n
    simp only [Chain.parameter,one_smul,neg_inj] at hh
    exact hh.symm
  have h : Covariant (basis (Q F.S m n)) (double (F.corrected t m n)) := by
    rw [he,basis_Q]
    exact F.encoded.vector_charge hm (F.inside_active t m n)
  have hh : (I / 2) • double (F.corrected t m n) = basis (F.corrected t m n) := by
    rw [double,level,smul_add,smul_smul,← add_smul,
      show (I:ℂ)/2 * -I + I/2 * -I = 1 by linear_combination -I_mul_I,one_smul]
  exact Vector.of_basis (hh ▸ h.smul (I/2))

theorem Tested.symbols (h : F.Tested t r) (hm : m ≤ n) (hs : 0 < s) :
    let U := formal (F.stepSeries t m n (fun _ => 1)) s
    coeff 0 U = 1 ∧
    coeff 1 U = (2*Complex.I/s) • (∑ i, Symmetric.spin s i ⊗ₖ Q F.S m n i) ∧
    Conjugation.secondLog U =
      (4*Complex.I/(s:ℂ)^2) • (∑ i, Symmetric.spin s i ⊗ₖ F.corrected t m n i) := by
  have hu := h.solution hm (fun _ => 1)
  rw [F.parameter_eq,← F.basis_Q] at hu
  exact spin_log _ _ hu (F.corrected_vector t hm) hs

end Cartesian.Family
end Kpz.Yangian.Corrected
