import Kpz.ThermalCurrent.VertexGradePhase
import Kpz.ThermalCurrent.VertexGradePoly
import Kpz.ThermalCurrent.VertexGradeLabels
import Kpz.ThermalCurrent.VertexPairOutside
import Kpz.ThermalCurrent.VertexPolynomialInside

/-!
# Thermal block estimates for a graded spectrum

One fixed choice of constants works for all the auxiliary spaces
with these grade and scale bounds. Neither the number of sites
nor the inverse temperature affects the choice.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Sparse Kpz.ThermalRegister
variable [NeZero d] {η : Bond d} {S : Kpz.LaxFamily.Setting N d} {B C K θ : ℝ}

theorem graded_inside (he : η.h = toCfg S.h) (v : Fin N → ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hθ' : θ < 1) (L : ℕ) :
    ∃ D ρ : ℝ, 0 < D ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {A : Rep S.𝔤 α}
      {J : Type*} [Fintype J] {P : PairSpectrum A S.V J} {g : J → ℕ}
      {R : Gate α d} {s : ℕ} {σ : ℝ},
      1 ≤ s → 0 < σ → 4*B ≤ σ → (s:ℝ) ≤ C*σ →
      GradeClusters P g R σ B L →
      (∀ m : ℕ, K * ((1+m:ℕ):ℝ)^2 ≤ s → Gap R S.V m θ) →
      ∀ β : ℝ, InsideBound η β (S.V.act v) R s D ρ 4 := by
  have hmax := hB.trans (le_max_left B (gradeCost B L))
  obtain ⟨D,ρ,hD,hρ,hρ',h⟩ := polynomial_inside he S.h_inv v hmax hC hK hθ hθ' L
  refine ⟨D,ρ,hD,hρ,hρ',?_⟩
  intro α _ _ _ A J _ P g R s σ hs hσ hlarge hratio hp hg
  refine h hp.rotates hp.valid hs hσ hratio ((hp.bound_pair hB).trans (le_max_left ..)) ?_ hg
  obtain ⟨c,hc,he⟩ := hp.poly hB hσ hlarge
  exact ⟨c,fun j hj => (hc j hj).trans (le_max_right ..),he⟩

theorem graded_outside (he : η.h = toCfg S.h) (v : Fin N → ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (L : ℕ) :
    ∃ D : ℝ, 0 < D ∧
    ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {A : Rep S.𝔤 α}
      {J : Type*} [Fintype J] {P : PairSpectrum A S.V J} {g : J → ℕ}
      {R : Gate α d} {s : ℕ} {σ : ℝ},
      1 ≤ s → 0 < σ → 4*B ≤ σ → (s:ℝ) ≤ C*σ →
      GradeClusters P g R σ B L → LaxData.Sectors A.T → A.cT ≠ 0 →
      ∀ {y : Fin N → ℝ} {W : Matrix α α ℂ} {U : One d},
      y ≠ 0 → W * Wᴴ = 1 → U * Uᴴ = 1 →
      twist (tp U) η.h = η.h → twist U (S.V.act y) = S.V.act y →
      twist (W ⊗ₖ U) (pairX A S.V) = pairX A S.V →
      ∀ β : ℝ, OutsideBound η β (S.V.act v) R s D 6 := by
  have hmax := hB.trans (le_max_left B (Real.pi * B))
  obtain ⟨D,hD,h⟩ := pair_outside he v hmax hC
  refine ⟨D,hD,?_⟩
  intro α _ _ _ A J _ P g R s σ hs hσ hlarge hratio hp Sec ha y W U hy hw ht hh hq hX
  refine h hs hσ hratio ((hp.bound_pair hB).trans (le_max_left ..))
    hp.valid ?_ hp.rotates Sec ha hy hw ht (hp.real hB hσ hlarge hw ht hX) hh hq hX
  obtain ⟨z,hz,hd⟩ := hp.approx hB hσ
  exact ⟨z,hz,hd.trans (div_le_div_of_nonneg_right (le_max_right ..) hσ.le)⟩

end Kpz.ThermalCurrent
