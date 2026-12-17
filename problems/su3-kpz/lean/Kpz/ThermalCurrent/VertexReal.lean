import Kpz.ThermalCurrent.VertexOutside

/-!
# The exterior estimate for correlated invariant states

A single physical conjugation is fixed for the entire family. In
this basis the estimate applies to every invariant real density,
without any independence between subintervals.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.ThermalRegister Kpz.ThermalState.Block Turn Filter
open scoped MatrixOrder ComplexOrder

/-- The exterior estimate in gt:lem:block(ii) does not require the
state to be a product or to arise from a Gibbs distribution. -/
theorem outside_real [NeZero d] {η : Bond d} {y : Fin N → ℝ}
    {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)]
    {F : LaxData S ι} (he : η.h = toCfg S.h) (h₁ : F.R1) (h₂ : F.R2)
    (hk : F.κX ≠ 0) (h₅ : F.R5) (h₆ : F.R6 y) (hy : y ≠ 0) (h₈ : F.R8)
    (v : Fin N → ℝ) :
    ∃ θ : One d, θ * θᴴ = 1 ∧ twist (tp θ) η.h = η.h ∧ twist θ (S.V.act y) = S.V.act y ∧
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ s : ℕ in atTop, ∀ hs : 1 ≤ s,
      ∀ {n x k : ℕ}, D * ((1+n+k:ℕ):ℝ)^5 ≤ s → x+2 ≤ n →
      ∀ {P : Obs d n}, 0 ≤ P → ntr P = 1 → SpinInvariant S.V P → twist (tp θ) P = P →
      let R := laxGate F h₁ s hs 0
      let X := padL d 0 n x 2 (η.jcur2 (S.V.act v))
      ‖contract P (stackValue R k X)‖ ≤ D * ((1+n+k:ℕ):ℝ)^5 / (s:ℝ)^2 := by
  obtain ⟨θ,hu,hh,hq,hgate⟩ := reality he h₆
  obtain ⟨B⟩ := family_size F h₈
  obtain ⟨T,ht⟩ := current_dual he
  have hd := stableCost_nonneg η B T
  have ha := averageCost_nonneg B
  refine ⟨θ,hu,hh,hq,_,outsideConstant_pos ha hd (norm_nonneg (η.jcur2 (S.V.act v))),?_⟩
  filter_upwards [B.eventually_good] with s hb hs n x k hsize hx P hp hn hi hr
  obtain ⟨hs',hb'⟩ := outside_arithmetic ha hd (norm_nonneg _) k n hb.size hsize
  refine le_trans (state_iterate h₁ hs he h₂ hb ht hx hp hn hi ?_ v k hs') hb'
  obtain ⟨_,_,h⟩ := h₅
  obtain ⟨Sec,_⟩ := h s hs
  obtain ⟨W,hw,_,hz,hR⟩ := hgate s hs
  exact currentOut_zero (rotates_lax h₁ hs 0) hi
    (Matrix.nonneg_iff_posSemidef.mp hp).isHermitian
    (invariant_conserves_basis he S.h_inv) hx Sec hb.variance.ne' hy hw hu hR hh hr hq
    (twist_aux hk hw hu hz hq)

end Kpz.ThermalCurrent
