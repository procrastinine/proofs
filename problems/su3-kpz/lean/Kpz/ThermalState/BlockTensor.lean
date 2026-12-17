import Kpz.ThermalState.BlockWord

/-!
# Contractions against the first block and the free remainder

For a tensor product of one-site matrices the normalized trace factors
at the first cut. A block expectation is contractive because its
density is positive and has normalized trace one.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

open Kpz.Rows Kpz.Experiment

omit [NeZero d] in
theorem trace_estimate {P : Obs d n} (hp : 0 ≤ P) (A : Obs d n) :
    ‖trace (P*A)‖ ≤ ‖A‖ * (trace P).re := by
  let C := CFC.sqrt P
  have hc : Cᴴ = C := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P)
  have hh : C * C = P := CFC.sqrt_mul_sqrt_self P
  have h := Kpz.Lax.norm_trace_le C (A * C)
  rw [hc, ← Matrix.mul_assoc, trace_mul_cycle, hh] at h
  have hs : hr C ^ 2 = (trace P).re := by rw [hr_sq, hc, hh]
  have hu := hr_mul_le (D := A) (norm_nonneg A)
    (fun v => Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv _ ℂ).symm v)) C
  exact (h.trans (mul_le_mul_of_nonneg_left hu (hr_nonneg _))).trans_eq
    (by rw [← hs]; ring)

theorem state_estimate {P : Obs d n} (hp : 0 ≤ P) (h1 : ntr P = 1) (A : Obs d n) :
    ‖ntr (P*A)‖ ≤ ‖A‖ := by
  have hh : 0 < (Fintype.card (Cfg d n) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : (Fintype.card (Cfg d n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [ntr, ← div_eq_inv_mul, div_eq_iff hc, one_mul] at h1
  rw [ntr, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hh]
  exact (trace_estimate hp A).trans_eq (by rw [h1, Complex.natCast_re, mul_comm])

theorem split_trace {k : ℕ} {A D E F : Obs d n} (ha : Before k A) (hd : After k D)
    (he : Before k E) (hf : After k F) :
    ntr (A*D * (E*F)) = ntr (A*E) * ntr (D*F) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, (commute_separate he hd).symm.eq,
    Matrix.mul_assoc E, ← Matrix.mul_assoc, ntr_separate (ha.mul he) (hd.mul hf)]

variable (η : Bond d) (β : ℝ)

/-- Contraction of a product observable with the first positive interval. -/
def singleValue (x : Word d) (l n : ℕ) :=
  ntr (single η β n * word x l (n+1))

/-- Contraction with the unnormalized Gibbs weight on `n+1` sites. -/
def uncut (x : Word d) (l n : ℕ) :=
  ntr (weight (η.HZ 0 (n+1)) β * word x l (n+1))

/-- Expectation within the normalized free block state. -/
def average (x : Word d) (l n : ℕ) := ntr (state η β n * word x l (n+1))

theorem average_norm (x : Word d) (l n : ℕ) :
    ‖average η β x l n‖ ≤ ‖word x l (n+1)‖ :=
  state_estimate (state_positive _ _ _) (state_normalized _ _ _) _

theorem average_one (x : Word d) {l n : ℕ} (hl : n < l) :
    average η β x l n = 1 := by
  rw [average, word_one _ hl, Matrix.mul_one, state_normalized]

theorem singleValue_eq (x : Word d) (l n : ℕ) :
    singleValue η β x l n = (mass η β n : ℂ) * average η β x l n := by
  rw [average, state, ← Complex.coe_smul, Matrix.smul_mul, ntr_smul, Complex.ofReal_inv,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (mass_pos _ _ _).ne'), singleValue]

theorem uncut_eq (x : Word d) (l n : ℕ) :
    uncut η β x l n = (Z η β (n+1) : ℂ) * gibbs (η.HZ 0 (n+1)) β (word x l (n+1)) := by
  rw [uncut, Z, normalizer_gibbs (by rw [HZ_bonds]; exact bondEnergy_herm _ _)]

theorem trace_first (x : Word d) (l : ℕ) {j k : ℕ} (h : j+1+k = n) :
    ntr (density η β n (activity η β) j * tailWeight η β n j * word x l (n+1)) =
      singleValue η β x l j * uncut η β (skip x (j+1-l)) (l-(j+1)) k := by
  have hp : 0+(j+1) ≤ n+1 := by omega
  have ht : j+1+(k+1) ≤ n+1 := by omega
  have he : Before (j+1) (padL d 0 (n+1) 0 (j+1) (word x l (j+1))) := by
    exact (pad_before _).weaken (by omega)
  rw [word_split x l (by omega : j+1+(k+1) = n+1),
    split_trace (density_before _ _ _ _ _) (tail_after _ _ _ _) he (pad_after _),
    ← pad_single η β n (by omega : j ≤ n), ← padL_mul hp, ntr_pad hp, ← pad_tail η β n h,
    ← padL_mul ht, ntr_pad ht]
  rfl

end Kpz.ThermalState.Block
