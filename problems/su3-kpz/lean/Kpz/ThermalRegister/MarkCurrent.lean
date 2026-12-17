import Kpz.ThermalRegister.CurrentCovariance

/-!
# A marked current leaves no single-register spin

For every invariant real block density the scattered current is
Hermitian and imaginary. Covariance would make it a scalar multiple
of the auxiliary spin, which is Hermitian and real in a nonzero
direction. This forces the scalar to vanish on the entire multiplet.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.Yangian Kpz.Experiment Kpz.Singlet

open Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
  {N d n o : ℕ} [NeZero d] {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}
  {η : Bond d} {R : Gate α d} {P : Obs d n} {y : Fin N → ℝ}

theorem currentOut_herm (η : Bond d) (R : Gate α d) (hp : Pᴴ = P)
    (h : o+2 ≤ n) {q : One d} (hq : qᴴ = q) :
    (currentOut η R P o q)ᴴ = currentOut η R P o q := by
  rw [currentOut_apply, ← contract_star, hp, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_siteHom, ← padL_conjTranspose h,
    η.jcur2_conjTranspose hq, Matrix.mul_assoc]

theorem currentOut_imag {W : Matrix α α ℂ} {θ : One d} (hw : W * Wᴴ = 1)
    (hu : θ * θᴴ = 1) (hr : twist (W ⊗ₖ θ) R.R = -R.R)
    (hh : twist (tp θ) η.h = η.h) (hp : twist (tp θ) P = P)
    (h : o+2 ≤ n) {q : One d} (hq : twist θ q = q) :
    twist W (currentOut η R P o q) = -currentOut η R P o q := by
  rw [currentOut_apply, twist_contract hw (tp_unitary hu), hp, twist_sweep hw hu hr,
    siteHom_apply, twist_kron, twist_one hw, twist_current hu hh hq h,
    ← siteHom_apply, ← siteHom_apply, map_neg, Matrix.mul_neg, Matrix.neg_mul, map_neg]

theorem currentOut_zero (hr : Rotates R A V) (hp : SpinInvariant V P) (hph : Pᴴ = P)
    (hc : ∀ a, η.Conserves (V.T a)) (h : o+2 ≤ n)
    (Sec : LaxData.Sectors A.T) (ha : A.cT ≠ 0) (hy : y ≠ 0)
    {W : Matrix α α ℂ} {θ : One d} (hw : W * Wᴴ = 1) (hu : θ * θᴴ = 1)
    (hr' : twist (W ⊗ₖ θ) R.R = -R.R) (hh : twist (tp θ) η.h = η.h)
    (hp' : twist (tp θ) P = P)
    (hv : twist θ (V.act y) = V.act y) (hw' : twist W (A.act y) = A.act y)
    (v : Fin N → ℝ) : currentOut η R P o (V.act v) = 0 := by
  obtain ⟨z,hz⟩ := currentOut_spin hr hp hc h Sec ha
  have h₁ := currentOut_herm η R hph h (V.act_herm y)
  have h₂ := currentOut_imag hw hu hr' hh hp' h hv
  rw [hz, conjTranspose_smul, A.act_herm] at h₁
  rw [hz, twist_smul, hw', h₁] at h₂
  have hz₀ : z • A.act y = 0 := by
    ext i j
    apply CharZero.eq_neg_self_iff.mp
    exact congrFun (congrFun h₂ i) j
  have hay : A.act y ≠ 0 := by
    intro hn
    have hl := Covariant.coeff_lc A (fun j => (y j:ℂ))
    rw [← A.act_eq_lc, hn, map_zero] at hl
    have he := (smul_eq_zero.mp hl.symm).resolve_left (Complex.ofReal_ne_zero.mpr ha)
    apply hy
    funext j
    exact Complex.ofReal_eq_zero.mp (congrFun he j)
  rw [hz, (smul_eq_zero.mp hz₀).resolve_right hay, zero_smul]

variable {S : Setting N d} {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
  {F : LaxData S ι} {s : ℕ}

/-- Cancellation for the one- or two-block density containing the
marked bond, uniformly in its position and in the inverse temperature. -/
theorem mark_current_zero (he : η.h = toCfg S.h) (h₁ : F.R1) (hk : F.κX ≠ 0)
    (h₆ : F.R6 y) (hy : y ≠ 0) (hs : 1 ≤ s) (Sec : LaxData.Sectors (F.aux s).T)
    (ha : (F.aux s).cT ≠ 0) (β : ℝ) (b : Mark) (v : Fin N → ℝ) :
    let R := laxGate F h₁ s hs 0
    contract (Mark.matrix η β b) (R.Ugᴴ *
      siteHom _ _ (padL d 0 (Mark.width b) (Mark.left b) 2 (η.jcur2 (S.V.act v))) *
        R.Ug) = 0 := by
  obtain ⟨θ,hu,hh,hq,hgate⟩ := reality he h₆
  obtain ⟨W,hw,_,hz,hr⟩ := hgate s hs
  exact currentOut_zero (rotates_lax h₁ hs 0) (mark_invariant he S.h_inv β b)
    (Matrix.nonneg_iff_posSemidef.mp (Mark.nonnegative η β b)).isHermitian
    (invariant_conserves_basis he S.h_inv) (Mark.bounds b) Sec ha hy hw hu hr hh
    (twist_mark hu hh β b) hq (twist_aux hk hw hu hz hq) v

end Kpz.ThermalRegister
