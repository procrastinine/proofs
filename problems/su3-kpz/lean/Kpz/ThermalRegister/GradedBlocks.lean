import Kpz.ThermalRegister.GradedWeights
import Kpz.ThermalRegister.ReverseComposition
import Kpz.ThermalRegister.ThermalBlocks

/-!
# Graded absorption in both sweep directions

A singleton can be treated using the same tracial estimate from
both sides. Longer blocks have two potentially different kernels,
each admitting its own reverse column test.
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

open DualSectors

variable [Nonempty α] {g : Fin (Sec.k+1) → ℕ} {D : Fin (Sec.k+1) → ℝ}

local notation "σ" => perm (A:=A) Sec
open Real Kpz.Experiment Kpz.Singlet Kpz.ThermalTransport

variable [NeZero d] {η : Bond d} {β B M : ℝ} {R : Gate α d} {r : ℕ}
  {m : Fin (Sec.k+1) → ℝ}

/-- A tracial supersolution for the local gate. -/
def Absorbs (Sec : LaxData.Sectors A.T) (R : Gate α d) (M : ℝ) : Prop :=
  1 ≤ M ∧ ∃ m : Fin (Sec.k+1) → ℝ, m 0 = 0 ∧ (∀ i, 0 ≤ m i) ∧
    (∀ i, i ≠ 0 → 1 + ∑ j, LaxData.pjl R.R (Sec.P i) (Sec.P j) * m j ≤ m i) ∧
    ∀ i, m i ≤ M

/-- One supersolution for a gate and for a second gate, in practice its reversal. -/
def AbsorbsBoth (Sec : LaxData.Sectors A.T) (R R' : Gate α d) (M : ℝ) : Prop :=
  1 ≤ M ∧ ∃ m : Fin (Sec.k+1) → ℝ, m 0 = 0 ∧ (∀ i, 0 ≤ m i) ∧
    (∀ i, i ≠ 0 → 1 + ∑ j, LaxData.pjl R.R (Sec.P i) (Sec.P j) * m j ≤ m i) ∧
    (∀ i, i ≠ 0 → 1 + ∑ j, LaxData.pjl R'.R (Sec.P i) (Sec.P j) * m j ≤ m i) ∧
    ∀ i, m i ≤ M

lemma AbsorbsBoth.left {R' : Gate α d} (h : AbsorbsBoth (A:=A) Sec R R' M) :
    Absorbs (A:=A) Sec R M := by
  obtain ⟨h₁,m,h₀,h₂,h₃,_,h₄⟩ := h
  exact ⟨h₁,m,h₀,h₂,h₃,h₄⟩

lemma Absorbs.both (h : Absorbs (A:=A) Sec R M) : AbsorbsBoth (A:=A) Sec R R M := by
  obtain ⟨h₁,m,h₀,h₂,h₃,h₄⟩ := h
  exact ⟨h₁,m,h₀,h₂,h₃,h₃,h₄⟩

lemma AbsorbsBoth.mono {R' : Gate α d} (h : AbsorbsBoth (A:=A) Sec R R' M) {M' : ℝ}
    (hM : M ≤ M') : AbsorbsBoth (A:=A) Sec R R' M' := by
  obtain ⟨h₁,m,h₀,h₂,h₃,h₃',h₄⟩ := h
  exact ⟨h₁.trans hM,m,h₀,h₂,h₃,h₃',fun i => (h₄ i).trans hM⟩

lemma Absorbs.mono (h : Absorbs (A:=A) Sec R M) {M' : ℝ} (hM : M ≤ M') :
    Absorbs (A:=A) Sec R M' := by
  obtain ⟨h₁,m,h₀,h₂,h₃,h₄⟩ := h
  exact ⟨h₁.trans hM,m,h₀,h₂,h₃,fun i => (h₄ i).trans hM⟩

lemma self_reverse (η : Bond d) (β : ℝ) (Sec : LaxData.Sectors A.T)
    (hR : R.Rᴴ = R.R) :
    reverseKernel (A:=A) η β R Sec 0 = stepKernel (A:=A) η β R Sec 0 := by
  have he : (R.Ug (r:=1))ᴴ = R.Ug (r:=1) := by
    rw [R.Ug_one, Gate.Rg, ← thA_conjTranspose, hR]
  funext i j
  unfold reverseKernel stepKernel killed
  rw [he]

lemma Absorbs.time (h : Absorbs (A:=A) Sec R M) (hr : Rotates R A S.V)
    (η : Bond d) (β : ℝ) :
    ∃ f : Fin (Sec.k+1) → ℝ, (∀ i, 1 ≤ f i) ∧ (∀ i, f i ≤ M) ∧
      ∀ i, 1 + ∑ j, stepKernel (A:=A) η β R Sec 0 i j * f j ≤ f i := by
  obtain ⟨hM,m,hz,hp,ht,hb⟩ := h
  let f (i : Fin (Sec.k+1)) := if i = 0 then 1 else m i
  have h (i : Fin (Sec.k+1)) :
      1 + ∑ j, stepKernel (A:=A) η β R Sec 0 i j * f j ≤ f i := by
    by_cases hi : i = 0
    · subst i
      simp [f, stepKernel, killed_zero R.Ug_unitary.1]
    refine le_trans ?_ ((ht i hi).trans (by simp [f,hi]))
    refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
    by_cases hj : j = 0
    · simp [stepKernel, killed, hj, hz]
    simp [stepKernel,killed,hj,state_singleton,kernel_singleton Sec hr,f]
  have hn (i : Fin (Sec.k+1)) : 0 ≤ f i := by
    unfold f
    split_ifs
    · norm_num
    exact hp i
  refine ⟨f,fun i => (le_add_of_nonneg_right (sum_nonneg fun j _ =>
    mul_nonneg (killed_nonneg (state_positive η β 0) i j) (hn j))).trans (h i),?_,h⟩
  intro i
  unfold f
  split_ifs
  · exact hM
  exact hb i

namespace GradeBounds

variable (C : GradeBounds (A:=A) Sec g D B r)
  (he : η.h = toCfg S.h) (hr : Rotates R A S.V) (β : ℝ)
  (h : Graded (A:=A) Sec g D R.R)
  (h₀ : reverseKernel (A:=A) η β R Sec 0 = stepKernel (A:=A) η β R Sec 0)
  (hM : Absorbs (A:=A) Sec R M)

variable {e : ℕ} [NeZero e] {ξ : Bond e} {Q : Gate α e}

include C in
/-- The polynomial loss for a product of blocks depends only on the grading
and the one-block hitting times, not on the dimension of each physical site. -/
theorem both_of_blocks (hs : SymmetricBlocks A ξ β Q)
    (h : ∀ {n : ℕ}, Graded (A:=A) Sec g D (Q.Ug (r:=n)))
    (hM : 1 ≤ M)
    (htime : ∃ f : Fin (Sec.k+1) → ℝ, (∀ i, 1 ≤ f i) ∧ (∀ i, f i ≤ M) ∧
      (∀ i, 1 + ∑ j, stepKernel (A:=A) ξ β Q Sec 0 i j * f j ≤ f i) ∧
      ∀ i, 1 + ∑ j, reverseKernel (A:=A) ξ β Q Sec 0 i j * f j ≤ f i) :
    Nonempty (Blocks C.grading (stepKernel (A:=A) ξ β Q Sec) M) ∧
      Nonempty (Blocks C.grading (reverseKernel (A:=A) ξ β Q Sec) M) := by
  obtain ⟨f,hf,hb,ht,ht'⟩ := htime
  constructor
  · refine ⟨fun j => dualKernel (A:=A) Sec Q.Ugᴴ (state ξ β j),
      fun j => (@h (j+1)).admissible C (hs.single j), f, hf, hb, hM, ht, ?_⟩
    rw [state_singleton, dual_singleton, ← state_singleton ξ β]
    exact ht'
  refine ⟨fun j => dualKernel (A:=A) Sec (Q.Ugᴴ)ᴴ (state ξ β j),
    fun j => (@h (j+1)).inverse.admissible C (hs.single j).inverse,
    f, hf, hb, hM, ht', ?_⟩
  rw [state_singleton, dual_singleton, conjTranspose_conjTranspose, ← state_singleton ξ β]
  exact ht

include he hr h h₀ hM in
theorem both :
    Nonempty (Blocks C.grading (stepKernel (A:=A) η β R Sec) M) ∧
      Nonempty (Blocks C.grading (reverseKernel (A:=A) η β R Sec) M) :=
  C.both_of_blocks β (symmetric_blocks he hr β) h.row hM.1 (by
    obtain ⟨f,h₁,h₂,h₃⟩ := hM.time hr η β
    exact ⟨f,h₁,h₂,h₃,h₀.symm ▸ h₃⟩)

include C

theorem chain_estimate (hs : SymmetricBlocks A ξ β Q)
    (L : Blocks C.grading (stepKernel (A:=A) ξ β Q Sec) M)
    (L' : Blocks C.grading (reverseKernel (A:=A) ξ β Q Sec) M)
    {n : ℕ} (js : List ℕ) (hn : js.length ≤ n) (i : Fin (Sec.k+1)) :
    let W := (B * Fintype.card α)^2
    let b := exp 1 * W * (((n:ℝ)+1)*W*M)^r * exp (-(hits 1 1 js:ℝ)/M)
    (∑ j, killed (A:=A) Sec Q.Ug (chain ξ β js).mat i j ≤ b) ∧
    (∑ j, killed (A:=A) Sec Q.Ugᴴ (chain ξ β js).mat i j ≤ b) := by
  have hf (j) : active (A:=A) Sec j = 0 ∨ active (A:=A) Sec j = 1 := by
    unfold active
    split_ifs <;> simp
  have h := L.survival hf js.reverse (n:=n) (by simpa using hn) i
  rw [hits_reverse] at h
  rw [hs.chain_kernel, hs.chain_reverse_kernel]
  exact ⟨h,L'.survival hf js hn i⟩

end GradeBounds

end Kpz.ThermalRegister
