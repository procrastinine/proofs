import Kpz.ThermalState.MarkSplit

/-!
# Vanishing spin and current means inside fixed blocks

The adjoint Casimir forces an invariant matrix to have zero pairing
with every local spin. Inserting the invariant bond on either side
of the density therefore proves the same cancellation for a current,
even when the bond itself crosses a renewal.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
open Kpz.Rows Kpz.Experiment
variable {N d n m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

/-- Commutation with all global infinitesimal spin rotations. -/
def SpinInvariant (V : Rep G (Fin d)) (P : Obs d n) :=
  ∀ a, Commute P (sumSpin (V.T a) n)

variable {P : Obs d n} {Q : Obs d m}

theorem SpinInvariant.tensor (hp : SpinInvariant V P) (hq : SpinInvariant V Q) :
    SpinInvariant V (Block.tensor P Q) := by
  intro a
  have hl : Commute (front n m P) (front n m (sumSpin (V.T a) n)) := by
    rw [commute_iff_eq, ← front_mul, ← front_mul, (hp a).eq]
  have hr : Commute (back n m Q) (back n m (sumSpin (V.T a) m)) := by
    rw [commute_iff_eq, ← back_mul, ← back_mul, (hq a).eq]
  rw [tensor_eq, split_spin]
  exact (hl.mul_left (commute_parts _ _).symm).add_right ((commute_parts _ _).mul_left hr)

omit [NeZero d] in
theorem SpinInvariant.loc_ad (hp : SpinInvariant V P) (i : Fin n) (a : Fin N) (q : One d) :
    ntr (P * loc i (adM (V.T a) q)) = 0 := by
  rw [← total_ad, ad_apply, Matrix.mul_sub, ntr_sub, ← Matrix.mul_assoc,
    show (∑ j : Fin n, loc j (V.T a)) = sumSpin (V.T a) n from rfl, (hp a).eq,
    Matrix.mul_assoc, ← Matrix.mul_assoc P, ntr_mul_comm (sumSpin (V.T a) n), sub_self]

omit [NeZero d] in
theorem SpinInvariant.loc_act (hp : SpinInvariant V P) (i : Fin n) (v : Fin N → ℝ) :
    ntr (P * loc i (V.act v)) = 0 := by
  have hz : ntr (P * loc i (V.cas (V.act v))) = 0 := by
    rw [Rep.cas, loc_sum, Finset.mul_sum, ntr_sum]
    exact sum_eq_zero fun a _ => hp.loc_ad i a _
  rw [V.cas_act, loc_smul, Matrix.mul_smul, ntr_smul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr G.Cadj_pos.ne')

omit [NeZero d] in
theorem SpinInvariant.sum_act (hp : SpinInvariant V P) (v : Fin N → ℝ) :
    ntr (P * sumSpin (V.act v) n) = 0 := by
  rw [sumSpin, Finset.mul_sum, ntr_sum]
  exact sum_eq_zero fun i _ => hp.loc_act i _

omit [NeZero d] in
theorem SpinInvariant.sum_basis (hp : SpinInvariant V P) (a : Fin N) :
    ntr (P * sumSpin (V.T a) n) = 0 := by
  simpa only [V.act_single_smul, Complex.ofReal_one, one_smul] using hp.sum_act (Pi.single a 1)

omit [NeZero d] in
theorem SpinInvariant.sum_ad (hp : SpinInvariant V P) (a : Fin N) (q : One d) :
    ntr (P * sumSpin (adM (V.T a) q) n) = 0 := by
  rw [sumSpin, Finset.mul_sum, ntr_sum]
  exact sum_eq_zero fun i _ => hp.loc_ad i _ _

variable (he : η.h = toCfg h) (hi : Invariant V h)
include he hi

theorem interval_invariant (β : ℝ) (j : ℕ) : SpinInvariant V (interval η β j).mat :=
  fun a => state_invariant η β (invariant_conserves_basis he hi a) j

theorem chain_invariant (β : ℝ) (js : List ℕ) : SpinInvariant V (chain η β js).mat := by
  induction js with
  | nil => exact fun a => Commute.one_left _
  | cons j js ih => exact (interval_invariant he hi β j).tensor ih

theorem mark_invariant (β : ℝ) (m : Mark) : SpinInvariant V (Mark.matrix η β m) := by
  have heq (P : Segment d) (hP : SpinInvariant V P.mat) {n : ℕ} (h : P.len = n) :
      SpinInvariant V (P.atLength n) := by
    subst n; simpa [Segment.atLength] using hP
  refine heq _ ?_ (Mark.length η β m)
  rcases m with ⟨i,j⟩|⟨i,j⟩
  · exact interval_invariant he hi β _
  · exact (interval_invariant he hi β i).tensor (interval_invariant he hi β j)

theorem SpinInvariant.current (hp : SpinInvariant V P) (v : Fin N → ℝ)
    {i : ℕ} (hi' : i+2 ≤ n) :
    ntr (P * padL d 0 n i 2 (η.jcur2 (V.act v))) = 0 := by
  let A := padL d 0 n i 2 η.h
  have ha : SpinInvariant V A := by
    intro a
    have hc := η.bondF_comm_total (invariant_conserves_basis he hi a) 0 n i
    rw [Bond.bondF, dite_eq_left (by omega), sub_zero, Int.toNat_natCast] at hc
    exact hc
  have hl : SpinInvariant V (P*A) := fun a => (hp a).mul_left (ha a)
  have hr : SpinInvariant V (A*P) := fun a => (ha a).mul_left (hp a)
  let j : Fin n := ⟨i+1, by omega⟩
  rw [Bond.jcur2, map_smul, map_sub, padL_mul hi', padL_mul hi',
    padL_loc hi' 0 1 j (by simp [j]), Matrix.mul_smul, ntr_smul, Matrix.mul_sub, ntr_sub]
  change Complex.I * (ntr (P * (A * loc j (V.act v))) - ntr (P * (loc j (V.act v) * A))) = 0
  rw [← Matrix.mul_assoc, hl.loc_act, ← Matrix.mul_assoc, ntr_mul_comm _ A,
    ← Matrix.mul_assoc, hr.loc_act, sub_zero, mul_zero]

end Kpz.ThermalState.Block
