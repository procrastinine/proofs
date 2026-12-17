import Kpz.ThermalCurrent.VertexLaxRules
import Kpz.ThermalCurrent.SparseGap

/-!
# Sparse-site control for the current of a rational Lax family

For a fixed spin multiplet and any charge-conserving bond, an auxiliary
width proportional to the square of the number of tested sites suffices
for the recurrence. Neither the coefficient nor the rate of contraction
depends on the location of the current or the length of the chain.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Sparse
open Turn Filter

/-- A quadratic threshold suffices for all the restrictions and differences
used to estimate `TcU` on an interval. -/
theorem controls [NeZero d] {η : Bond d}
    {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)]
    {F : LaxData S ι} (hi : ∀ a, η.Conserves (S.V.T a)) (h₁ : F.R1)
    (hk : F.κX ≠ 0) (h₈ : F.R8) :
    ∃ K C θ : ℝ, 0 < K ∧ 0 < C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ᶠ s : ℕ in atTop, ∀ hs : 1 ≤ s, ∀ {n x : ℕ} (hx : x+2 ≤ n) (J : ℕ),
        K * ((1+J:ℕ):ℝ)^2 ≤ s →
        Control (laxGate F h₁ s hs 0) (currents η S.V n x) (bondSites hx) J θ
          (C * (1+(J:ℝ)) / s) := by
  obtain ⟨B⟩ := family_size F h₈
  obtain ⟨c,hc,θ,hθ,hθ',hg⟩ := lax_gap hk h₁ h₈
  refine ⟨c * 4^2,localConstant B,θ,by positivity,localConstant_pos B,hθ,hθ',?_⟩
  filter_upwards [B.eventually_good,hg] with s hb hgap hs n x hx J hsize
  refine lax_control h₁ hs hi hb hx hθ.le (hgap hs (J+3) ?_)
  refine le_trans ?_ hsize
  rw [mul_assoc c, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  linarith [(Nat.cast_nonneg J : 0 ≤ (J:ℝ))]

end Sparse
end Kpz.ThermalCurrent
