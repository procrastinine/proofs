import Kpz.ThermalRegister.Weights

/-!
# Absorption of the auxiliary spin by thermal blocks

The singleton density is the identity. At zero rapidity its two
orientations give the same register transitions, so the absorption
time obtained at infinite temperature supplies a test for every
singleton. The other blocks only need to preserve a common
weighted norm.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}


open Kpz.Experiment Kpz.Singlet Real

theorem Grading.Admissible.rev_estimate {W b : ℝ} {G : Grading ι W 0}
    {p r : ι → ι → ℝ} (h : G.Admissible p r) (hb : 0 ≤ b)
    (hrow : ∀ i, ∑ j, p i j ≤ b) (i : ι) : ∑ j, r i j ≤ W * b := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right G.mass hb)
  rw [Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  have hij : G.g j = G.g i := by have := G.depth i; have := G.depth j; omega
  apply le_trans (le_mul_of_one_le_left (h.revNonneg i j) (G.lower i))
  rw [← h.reversible j i hij]
  exact mul_le_mul_of_nonneg_left
    ((single_le_sum (fun l _ => h.nonneg j l) (mem_univ i)).trans (hrow j)) (G.nonneg j)

variable [NeZero d] [Nonempty α]
  {η : Bond d} {R : Gate α d} {B M : ℝ}

theorem kernel_neg (Sec : LaxData.Sectors A.T) (U : Matrix (α × ι) (α × ι) ℂ)
    (P : Matrix ι ι ℂ) (i j : Fin (Sec.k+1)) :
    kernel (A := A) Sec (-U) P i j = kernel (A := A) Sec U P i j := by
  simp only [kernel, flow, vcj_apply, conjTranspose_neg, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg]

theorem kernel_same (η : Bond d) (β : ℝ) (Sec : LaxData.Sectors A.T)
    (hr : R.Rᴴ = -R.R) :
    reverseKernel (A := A) η β R Sec 0 = stepKernel (A := A) η β R Sec 0 := by
  have he : (R.Ug (r:=1))ᴴ = -R.Ug (r:=1) := by
    rw [R.Ug_one, Gate.Rg, ← thA_conjTranspose, hr, map_neg]
  funext i j
  unfold reverseKernel stepKernel killed
  rw [he, kernel_neg]

variable (C : Scales (A := A) Sec R B)
  (he : η.h = toCfg S.h) (hr : Rotates R A S.V) (β : ℝ)
  {m : Fin (Sec.k+1) → ℝ}

def Scales.blocks (hz : m 0 = 0) (hp : ∀ i, 0 ≤ m i)
    (ht : ∀ i, i ≠ 0 → 1 + ∑ j, LaxData.pjl R.R (Sec.P i) (Sec.P j) * m j ≤ m i)
    (hb : ∀ i, m i ≤ M) (hM : 1 ≤ M) :
    Blocks C.grading (stepKernel (A := A) η β R Sec) M := by
  let time (i : Fin (Sec.k+1)) := if i = 0 then 1 else m i
  have h (i : Fin (Sec.k+1)) :
      1 + ∑ j, stepKernel (A := A) η β R Sec 0 i j * time j ≤ time i := by
    by_cases hi : i = 0
    · subst i
      simp [time, stepKernel, killed_zero R.Ug_unitary.1]
    refine le_trans ?_ ((ht i hi).trans (by simp [time,hi]))
    refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
    by_cases hj : j = 0
    · simp [stepKernel, killed, hj, hz]
    simp [stepKernel,killed,hj,state_singleton,kernel_singleton Sec hr,time]
  have hn (i : Fin (Sec.k+1)) : 0 ≤ time i := by
    unfold time
    split_ifs
    · norm_num
    exact hp i
  have hu (i : Fin (Sec.k+1)) : time i ≤ M := by
    unfold time
    split_ifs
    · exact hM
    exact hb i
  exact ⟨reverseKernel (A := A) η β R Sec,
    fun j => C.admissible (symmetric_state he hr β j), time, fun i => (le_add_of_nonneg_right (sum_nonneg fun j _ =>
      mul_nonneg (killed_nonneg (state_positive η β 0) i j) (hn j))).trans (h i), hu, hM, h, by
    rw [kernel_same η β Sec C.skew]
    exact h⟩

include he hr C

theorem Scales.chain_estimate (L : Blocks C.grading (stepKernel (A := A) η β R Sec) M)
    (js : List ℕ) (i : Fin (Sec.k+1)) :
    let b := exp 1 * (B * Fintype.card α)^4 * exp (-(hits 1 1 js:ℝ)/M)
    (∑ j, killed (A := A) Sec R.Ug (chain η β js).mat i j ≤ b) ∧
    (∑ j, killed (A := A) Sec R.Ugᴴ (chain η β js).mat i j ≤ b) := by
  let W := (B * Fintype.card α)^2
  let b := exp 1 * W * exp (-(hits 1 1 js:ℝ)/M)
  have hb : 0 ≤ b := by dsimp [b,W]; positivity
  have hf (j) : active (A := A) Sec j = 0 ∨ active (A := A) Sec j = 1 := by
    unfold active
    split_ifs <;> simp
  have ht (k) : ∑ j, killed (A := A) Sec R.Ug (chain η β js).mat k j ≤ b := by
    rw [chain_kernel he hr]
    have h := L.survival hf js.reverse le_rfl k
    rw [hits_reverse, pow_zero, mul_one] at h
    exact h
  have hW : W * b = exp 1 * (B * Fintype.card α)^4 * exp (-(hits 1 1 js:ℝ)/M) := by
    dsimp [W,b]; ring
  dsimp only
  rw [← hW]
  exact ⟨(ht i).trans (le_mul_of_one_le_left hb C.grading.size),
    (C.admissible (symmetric_chain he hr β js)).rev_estimate hb ht i⟩

end Kpz.ThermalRegister
