import Kpz.ThermalState.Support

/-!
# Positive partial traces and product traces

The normalized partial trace over a prefix leaves the identity on
that prefix. We prove positivity, the bimodule identity with respect
to the remaining sites, and exact factorization of disjoint traces.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

variable {X Y : Obs d n} {p : ℕ}

omit [NeZero d] in
theorem sitePtr_nonneg (i : Fin n) (hx : 0 ≤ X) : 0 ≤ (siteMU i).ptr X := by
  unfold MU.ptr
  rw [Fintype.card_fin, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.coe_smul]
  refine smul_nonneg (by positivity) (Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => ?_)
  have he := star_right_conjugate_nonneg hx ((siteMU i).E a b)
  rwa [star_eq_conjTranspose, siteMU_star i] at he

omit [NeZero d] in
theorem ptrLeft_nonneg (p : ℕ) (hx : 0 ≤ X) : 0 ≤ ptrLeft X p := by
  induction p with
  | zero => exact hx
  | succ p ih =>
    rw [ptrLeft]
    split_ifs
    · exact sitePtr_nonneg _ ih
    · exact ih

omit [NeZero d] in
theorem ptrLeft_sub (p : ℕ) (X Y : Obs d n) :
    ptrLeft (X-Y) p = ptrLeft X p - ptrLeft Y p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [ptrLeft]
    split_ifs <;> rw [ih]
    rw [MU.ptr_sub]

omit [NeZero d] in
theorem ptrLeft_smul (p : ℕ) (c : ℂ) (X : Obs d n) :
    ptrLeft (c • X) p = c • ptrLeft X p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [ptrLeft]
    split_ifs <;> rw [ih]
    rw [MU.ptr_smul]

omit [NeZero d] in
theorem ptrLeft_mul_right (hy : After p Y) (X : Obs d n) :
    ptrLeft (X * Y) p = ptrLeft X p * Y := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have he := ih (hy.weaken (Nat.le_succ p))
    simp only [ptrLeft]
    split_ifs with hp <;> rw [he]
    exact (siteMU _).ptr_mul_right (hy _ (Nat.lt_succ_self _)) _

omit [NeZero d] in
theorem ptrLeft_mul_left (hy : After p Y) (X : Obs d n) :
    ptrLeft (Y * X) p = Y * ptrLeft X p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have he := ih (hy.weaken (Nat.le_succ p))
    simp only [ptrLeft]
    split_ifs with hp <;> rw [he]
    exact (siteMU _).ptr_mul_left (hy _ (Nat.lt_succ_self _)) _

theorem trace_ptrLeft (p : ℕ) (X : Obs d n) : trace (ptrLeft X p) = trace X := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [ptrLeft]
    split_ifs
    · rw [MU.trace_ptr, ih]
    · exact ih

theorem ptrLeft_before (hx : Before p X) :
    ptrLeft X p = ntr X • (1 : Obs d n) := by
  have hs : ∀ i, (siteMU i).Comm (ptrLeft X p) := by
    intro i
    rcases lt_or_ge i.val p with hi|hi
    · exact after_ptrLeft X p i hi
    · exact before_ptrLeft hx p i hi
  rw [scalar_of_avoid hs, ntr, trace_ptrLeft, ntr]

theorem trace_separate (hx : Before p X) (hy : After p Y) :
    trace (X * Y) = ntr X * trace Y := by
  rw [← trace_ptrLeft p, ptrLeft_mul_right hy, ptrLeft_before hx, Matrix.smul_mul,
    Matrix.one_mul, trace_smul, smul_eq_mul]

theorem trace_pairing_right (hy : After p Y) (X : Obs d n) :
    trace (X * Y) = trace (ptrLeft X p * Y) := by
  rw [← trace_ptrLeft p (X * Y), ptrLeft_mul_right hy]

/-- Cyclicity holds in the variables traced out. -/
theorem ptrLeft_cycle (hx : Before p X) (Y : Obs d n) :
    ptrLeft (X * Y) p = ptrLeft (Y * X) p := by
  let Z := ptrLeft (X * Y) p - ptrLeft (Y * X) p
  have hz : After p Z := (after_ptrLeft _ _).sub (after_ptrLeft _ _)
  have he : trace (Z * Zᴴ) = 0 := by
    change trace ((ptrLeft (X * Y) p - ptrLeft (Y * X) p) * Zᴴ) = _
    rw [Matrix.sub_mul, trace_sub, ← trace_pairing_right hz.adjoint,
      ← trace_pairing_right hz.adjoint, Matrix.trace_mul_cycle,
      Matrix.trace_mul_comm, Matrix.mul_assoc, (commute_separate hx hz.adjoint).eq, sub_self]
  apply sub_eq_zero.mp
  have hn : ‖hsEquiv Zᴴ‖^2 = 0 := by
    rw [norm_hsEquiv_sq, conjTranspose_conjTranspose, he, Complex.zero_re]
  have hz' := norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  have hZ := hsEquiv.injective (hz'.trans hsEquiv.map_zero.symm)
  exact conjTranspose_eq_zero.mp hZ

end Kpz.ThermalState
