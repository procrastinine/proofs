import Kpz.ThermalCurrent.SpinTransfer

/-!
# The ordered Yangian pair in two successive differences

The auxiliary commutator at the later site has the opposite sign
to the local adjoint action. After tracing the earlier difference
this gives exactly the ordered orientation used by the thermal
current identity.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {s : ℕ} (F : LaxData S ι)
    (h₁ : F.R1) (hs : 1 ≤ s) (u : ℝ)

theorem lax_transfer :
    SpinTransfer (F.aux s) S.V (laxGate F h₁ s hs u)
      ((F.κX^2 * S.𝔤.Cadj * (F.aux s).cT / (2*(u^2+F.W s)):ℝ):ℂ) :=
  vertex_single_spin F h₁ hs u

theorem vertex_pair_sum (v : Fin N → ℝ) (n : ℕ) :
    ptrA (∑ j : Fin n, ∑ i ∈ Iio j, vertexDelta (laxGate F h₁ s hs u) i
      ((Complex.I * u / ((u^2+F.W s:ℝ):ℂ)) •
        adM (auxHom (ι s) _ ((F.aux s).act v)) (thA j (F.Z s)))) =
      ((F.κX^3 * S.𝔤.Cadj * (F.aux s).cT * u / (2*(u^2+F.W s)^2):ℝ):ℂ) •
        ordered S.V (S.V.act v) n := by
  have hy (j : Fin n) :
      (Complex.I * u / ((u^2+F.W s:ℝ):ℂ)) •
        adM (auxHom (ι s) _ ((F.aux s).act v)) (thA j (F.Z s)) =
      (Complex.I * ((F.κX * u / (u^2+F.W s):ℝ):ℂ)) • adM
        (auxHom (ι s) _ ((F.aux s).act v))
        (vertexCoupling (F.aux s) (fun k => loc j (S.V.T k))) := by
    rw [vertex_Z_loc,map_add,map_smul,map_smul,ad_eq_zero
      (show auxHom (ι s) (Cfg _ n) ((F.aux s).act v) * 1 =
        1 * auxHom (ι s) _ ((F.aux s).act v) by simp),smul_zero,add_zero,smul_smul]
    congr 1
    push_cast
    ring
  rw [(lax_transfer F h₁ hs u).pair_sum hy]
  congr 1
  push_cast
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
  ring

theorem vertex_spin_sum (v : Fin N → ℝ) (n : ℕ) :
    ptrA (∑ i : Fin n, vertexDelta (laxGate F h₁ s hs u) i
      (auxHom (ι s) _ ((F.aux s).act v))) =
      ((F.κX^2 * S.𝔤.Cadj * (F.aux s).cT / (2*(u^2+F.W s)):ℝ):ℂ) •
        Block.sumSpin (S.V.act v) n :=
  (lax_transfer F h₁ hs u).spin_sum v n

end Kpz.ThermalCurrent
