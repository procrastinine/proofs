module

public import Kpz.Profile.WaveSquareWindowed
public import Kpz.Profile.WaveSquareShortStep
public import Kpz.Profile.WaveSquareAveragedProjection

/-!
# A common majorant for projections and holomorphic kernels

Each sample is measured by a product of the disk norms of two edges.
The same bound controls the operator on the Fourier circle and the
extension of the scalar kernel away from it.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square

namespace Cauchy

variable {n : ℕ} [NeZero n] {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

lemma av_bound (B : Colours n R) : ‖av B‖ ≤ ‖B‖ := by
  rw [av_apply,norm_smul,norm_inv,Complex.norm_natCast,Matrix.trace]
  have h := norm_sum_le Finset.univ (fun i => B i i)
  have hs := h.trans (Finset.sum_le_sum (fun i _ => Matrix.norm_apply_le_linfty_opNorm B i i))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans_eq
    (inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)) _)

end Cauchy

namespace Circle

open Disk Schur Square.Cauchy Symbol

variable {n : ℕ} {A : Disk.Table n}

def guard (e : Bool) (A : Disk.Table n) :=
  (n:ℝ)^2 * Disk.Table.size 0 (Disk.Table.edge e e A)

def budget (A : Disk.Table n) := guard true A * guard false A

lemma guard_pos (e : Bool) (A : Disk.Table n) : 0 ≤ guard e A :=
  mul_nonneg (sq_nonneg _) (Disk.Table.size_pos _ _)

lemma budget_pos (A : Disk.Table n) : 0 ≤ budget A :=
  mul_nonneg (guard_pos _ _) (guard_pos _ _)

lemma read_guard (A : Disk.Table n) (e : Bool) {w : ℂ} (hw : ‖w‖ ≤ 3) :
    ‖A.read e e w‖ ≤ guard e A ∧ ‖(A.read e e (conj w))ᴴ‖ ≤ guard e A := by
  have he (i j : Fin n) (z : ℂ) (hz : ‖z‖ ≤ 3) :
      ‖A.read e e z i j‖ ≤ Disk.Table.size 0 (Disk.Table.edge e e A) :=
    Disk.Table.entry_size 0 (Disk.Table.edge e e A) i j (z:=z) (by rw [abs_zero,zero_add]; linarith)
  constructor
  · exact colours_norm _ (fun i j => he i j w hw)
  apply colours_norm
  intro i j
  rw [conjTranspose_apply,norm_star]
  exact he j i _ (by rw [Complex.norm_conj]; exact hw)

lemma pair_guard (A : Disk.Table n) {w : ℂ} (hw : 1/2 ≤ ‖w‖) (hw' : ‖w‖ ≤ 3/2) :
    ‖Disk.Table.loop 1 w A‖ ≤ budget A ∧ ‖Disk.Table.back 1 w A‖ ≤ budget A := by
  obtain ⟨ha,hb⟩ := coordinate_bound hw hw'
  obtain ⟨hP,hP'⟩ := read_guard A false ha
  obtain ⟨hR,hR'⟩ := read_guard A true hb
  constructor
  · exact (norm_mul_le _ _).trans (mul_le_mul hR' hP (norm_nonneg _) (guard_pos _ _))
  rw [budget,mul_comm]
  exact (norm_mul_le _ _).trans (mul_le_mul hP' hR (norm_nonneg _) (guard_pos _ _))

lemma observation_guard [NeZero n] (A : Disk.Table n) {p : ℂ × ℂ} (hp : p ∈ band) :
    ‖Disk.Table.observation 1 p A‖ ≤ budget A * budget A := by
  have hu := (pair_guard A (w:=p.1) (by rw [hp.1]; norm_num) (by rw [hp.1]; norm_num)).2
  have hv := (pair_guard A hp.2.1 hp.2.2).1
  exact (av_bound (Disk.Table.back 1 p.1 A * Disk.Table.loop 1 p.2 A)).trans
    ((norm_mul_le _ _).trans (mul_le_mul hu hv (norm_nonneg _) (budget_pos _)))

lemma flag_guard (e : Bool) (A : Disk.Table n) :
    ‖applyMatrix (flag A e e)‖ ≤ guard e A ∧ ‖applyMatrix (dualFlag A e e)‖ ≤ guard e A := by
  constructor
  · apply colours_norm
    intro i j
    refine (multiplier_norm _).trans ((ContinuousMap.norm_le_of_nonempty _).mpr ?_)
    intro x
    exact Disk.Table.entry_size 0 (Disk.Table.edge e e A) i j (z:=coordinate e x)
      (by rw [abs_zero,zero_add]; linarith [coordinate_norm e x])
  apply colours_norm
  intro i j
  refine (multiplier_norm _).trans ((ContinuousMap.norm_le_of_nonempty _).mpr ?_)
  intro x
  change ‖conj (A.read e e (conj (coordinate e x)) j i)‖ ≤ _
  rw [Complex.norm_conj]
  exact Disk.Table.entry_size 0 (Disk.Table.edge e e A) j i (z:=conj (coordinate e x))
    (by rw [abs_zero,zero_add,Complex.norm_conj]; linarith [coordinate_norm e x])

lemma rotor_guard (hA : A.Factorization) (K₀ : Op Space) :
    ‖rotor K₀ A‖ ≤ budget A * ‖block n (hardy K₀)‖ * budget A := by
  obtain ⟨hP,hP'⟩ := flag_guard false A
  obtain ⟨hR,hR'⟩ := flag_guard true A
  rw [rotor,projection,loopUnit_val hA,loopUnit_inverse hA,wave,dualWave,map_mul,map_mul]
  refine triple ?_ le_rfl ?_
  · rw [budget,mul_comm]
    exact (norm_mul_le _ _).trans (mul_le_mul hP' hR (norm_nonneg _) (guard_pos _ _))
  exact (norm_mul_le _ _).trans (mul_le_mul hR' hP (norm_nonneg _) (guard_pos _ _))

end Circle

end Kpz.Profile.UniformColour.Certificate.Square
