import Kpz.Ballistic.PhysicalResponse

/-!
# Product response at large auxiliary width

After division by the width the first term of the product rule tends
to zero. The other term is the derivative of the physical end mean in
the direction selected by the limiting auxiliary spin.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.ThermalOrder Kpz.ThermalCurrent.Reduction

variable {N d m : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {D : Rep 𝔤 (Fin m)} {p q : Fin N → ℝ}

namespace Gaps

open Kpz.ThermalOrder.Boundary (vary vary_admissible commute_of_bracket)
open Kpz.ThermalDefect
variable [NeZero d] {η : Bond d} {β : ℝ} {ψ Q : One d}
variable {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
    [∀ s, Nonempty (ι s)] (A : ∀ s, Generators 𝔤 (ι s))
    {w : Fin N → ℝ} {φ : ℕ → ℕ}

omit [NeZero d] [∀ s, Nonempty (ι s)] in
lemma field_limit (hw : Tendsto (perWidth A p ∘ φ) atTop (𝓝 w)) (q : Fin N → ℝ) (b : Fin N) :
    Tendsto (fun i => field (A (φ i)) p q b 0 / (φ i:ℂ)) atTop (𝓝 (w b:ℂ)) := by
  refine ((tendsto_pi_nhds.mp hw b).ofReal).congr fun i => ?_
  simp only [Function.comp_apply,perWidth,Pi.smul_apply,smul_eq_mul,field_zero,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv,mul_comm]

lemma product_rule {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (D : Generators 𝔤 α)
    (hp : Admissible η (V.act p)) (hu : Admissible η (V.act q))
    (hq : q ∈ Drude.center 𝔤 p) (β : ℝ) :
    deriv (independent η β (D.act p) (V.act p) (D.act q) (V.act q) D.T V.T) 0 =
      ∑ b, (deriv (field D p q b) 0 * physical η β (V.act p) (V.act q) (V.T b) 0 +
        field D p q b 0 * deriv (physical η β (V.act p) (V.act q) (V.T b)) 0) := by
  have hc : Commute (V.act p) (V.act q) :=
    (commute_of_bracket (mem_centralizer.mp (Drude.center_le 𝔤 p hq))).symm
  apply HasDerivAt.deriv
  refine HasDerivAt.fun_sum
    (A:=fun b t => field D p q b t * physical η β (V.act p) (V.act q) (V.T b) t) fun b _ => ?_
  exact (field_diff D hq b).hasDerivAt.mul (physical_diff hc hp hu _ _).hasDerivAt

theorem product_limit (hv : Concentrated A p φ)
    (hp : Admissible η (V.act p)) (hu : Admissible η (V.act q))
    (hq : q ∈ Drude.center 𝔤 p) (β : ℝ)
    (hn : ∃ k : ℕ, ∀ᶠ s in atTop, Fintype.card (ι s) ≤ (s+1)^k)
    (hφ : StrictMono φ) (hw : Tendsto (perWidth A p ∘ φ) atTop (𝓝 w)) :
    Tendsto (fun i => deriv (independent η β ((A (φ i)).act p) (V.act p)
      ((A (φ i)).act q) (V.act q) (A (φ i)).T V.T) 0 / (φ i:ℂ)) atTop
      (𝓝 (deriv (physical η β (V.act p) (V.act q) (V.act w)) 0)) := by
  have hc : Commute (V.act p) (V.act q) :=
    (commute_of_bracket (mem_centralizer.mp (Drude.center_le 𝔤 p hq))).symm
  rw [(physical_deriv hc hp hu β V w).deriv]
  simp_rw [product_rule _ hp hu hq,Finset.sum_div]
  refine tendsto_finsetSum _ fun b _ => ?_
  let f := physical η β (V.act p) (V.act q) (V.T b)
  have ht := ((response_limit A hφ hv hq hn b).mul_const (f 0)).add
    ((field_limit A hw q b).mul_const (deriv f 0))
  rw [zero_mul,zero_add] at ht
  refine ht.congr fun i => ?_
  simp only [f,add_div,div_mul_eq_mul_div]

end Gaps

end Kpz.Ballistic
