import Kpz.YangianEnergy.RingMean
import Kpz.YangianEnergy.TiltedVariance
import Kpz.YangianEnergy.Geometric

/-!
# A current mean in two fields

The negative mean per microscopic site is taken in the Gibbs state
with a field for the next charge and a field for the spin. Its spin
derivative will be the current drift. The normalization allows any
positive number m of microscopic sites per cell.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.Yangian.Periodic

open Kpz.ThermalHierarchy Filter

variable {d m n : ℕ} [NeZero d] [NeZero m] [NeZero n] {h W Y : Two d}
    (hh : hᴴ = h) (hw : Wᴴ = W) (hy : Yᴴ = Y) (J : Two d) (β : ℝ)

def fields (h W Y : Two d) (β : ℝ) (x : ℝ × ℝ) :=
  tilt (tilt h β W x.1) 1 Y x.2

omit [NeZero d] in
include hh hw hy in
lemma fields_herm (x : ℝ × ℝ) : (fields h W Y β x)ᴴ = fields h W Y β x :=
  tilt_herm (tilt_herm hh hw β x.1) hy 1 x.2

def fieldMean (m : ℕ) (h W Y J : Two d) (β : ℝ) (n : ℕ) (x : ℝ × ℝ) : ℝ :=
  if hn : 4 ≤ n then
    let _ : NeZero n := ⟨by omega⟩
    (gibbs (hamiltonian hn (fields h W Y β x)) 1 (hamiltonian hn J)).re / -((m*n:ℕ):ℝ)
  else 0

omit [NeZero d] [NeZero m] in
lemma fieldMean_eq (hn : 4 ≤ n) (x : ℝ × ℝ) :
    fieldMean m h W Y J β n x =
      (gibbs (tilt (tilt (hamiltonian hn h) β (hamiltonian hn W) x.1)
        1 (hamiltonian hn Y) x.2) 1 (hamiltonian hn J)).re / -((m*n:ℕ):ℝ) := by
  rw [fieldMean, dite_eq_left hn, tilt_hamiltonian, tilt_hamiltonian]
  rfl

omit [NeZero d] [NeZero m] in
lemma fieldMean_local (hn : 4 ≤ n) (x : ℝ × ℝ) (i : Fin n) :
    fieldMean m h W Y J β n x =
      (gibbs (hamiltonian hn (fields h W Y β x)) 1 (link hn J i)).re / -(m:ℝ) := by
  rw [fieldMean_eq J β hn, tilt_hamiltonian, tilt_hamiltonian, ← fields, sum_mean hn _ J i]
  simp only [Nat.cast_mul, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  field_simp

include hh hw hy

theorem fieldMean_geometric (m : ℕ) [NeZero m] :
    Geometric {x : ℝ × ℝ | |x.1| ≤ 1 ∧ |x.2| ≤ 1} (fieldMean m h W Y J β) := by
  let K := |β| * ‖h‖ + ‖W‖ + ‖Y‖
  obtain ⟨C,ρ,hc,hp,hr,he⟩ := uniform_mean d K (by unfold K; positivity)
  let u := fun x => (bulkValue (openBond (fields_herm hh hw hy β x)) 1 (toCfg J)).re / -(m:ℝ)
  refine Geometric.of_limit (u := u) (C := C * ‖J‖) (by positivity) hp hr ?_
  filter_upwards [eventually_ge_atTop 12] with n hn
  let _ : NeZero n := ⟨by omega⟩
  intro x hx
  have hb : ‖fields h W Y β x‖ ≤ K := by
    refine (tilt_norm _ _ (T := 1) (by norm_num : |(1:ℝ)| ≤ 1) hx.2).trans ?_
    rw [abs_one, one_mul]
    exact add_le_add (by simpa only [abs_abs] using tilt_norm h W (T := |β|) (β := β) le_rfl hx.1) le_rfl
  have h := he (fields_herm hh hw hy β x) hb J (by omega : 4 ≤ n) hn 0
  unfold u
  rw [fieldMean_local J β (by omega : 4 ≤ n) x 0, ← sub_div, abs_div, abs_neg,
    ← Complex.sub_re, mul_right_comm]
  have hm : 1 ≤ |(m:ℝ)| := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast NeZero.pos m
  exact (div_le_self (abs_nonneg _) hm).trans ((Complex.abs_re_le_norm _).trans h)

end Kpz.Yangian.Periodic
