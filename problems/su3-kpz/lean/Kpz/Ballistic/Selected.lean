import Kpz.Ballistic.ProductLimit
import Kpz.ThermalOrder.EndPositive

/-!
# A criterion for a ballistic direction

If the integrated susceptibility pairs a central charge nontrivially
with a limit of the scaled auxiliary spin, the charge has a nonzero
zero-frequency atom. Only one finite auxiliary width is needed after
taking the limit.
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
open Kpz.ThermalOrder.Boundary (rational_end chi integrated_positive)
open Kpz.ThermalRegister
variable {k : Two d} {σ : ℝ} {y : Fin N → ℝ}

lemma derivative_eq (he : η.h = toCfg k) (hi : Invariant V k)
    (hy : y ≠ 0) (ht : Test V k σ (V.act y)) (hσ : σ ≠ 0)
    (hq : q ∈ Drude.center 𝔤 p) (hw : w ∈ Drude.center 𝔤 p) (β : ℝ) :
    (deriv (physical η β (V.act p) (V.act q) (V.act w)) 0).re =
      ∫ v in (0:ℝ)..1, chi (act_admissible he hi p) (v*β) (V.act w) (V.act q) := by
  have hc := mem_centralizer.mp (Drude.center_le 𝔤 p hq)
  have hd := physical_diff (commute_of_bracket hc).symm (act_admissible he hi p)
    (act_admissible he hi q) β (V.act w)
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt).unique
    (rational_end he hi hy ht hσ hc (mem_centralizer.mp (Drude.center_le 𝔤 p hw))
      (Drude.mem_center.mp hw q (Drude.center_le 𝔤 p hq)) β).2

theorem nonzero_response (he : η.h = toCfg k) (hi : Invariant V k)
    (hy : y ≠ 0) (ht : Test V k σ (V.act y)) (hσ : σ ≠ 0)
    (hq : q ∈ Drude.center 𝔤 p) (hw : w ∈ Drude.center 𝔤 p)
    (hn : ∃ k : ℕ, ∀ᶠ s in atTop, Fintype.card (ι s) ≤ (s+1)^k)
    (hcon : Concentrated A p φ)
    (hφ : StrictMono φ) (hw' : Tendsto (perWidth A p ∘ φ) atTop (𝓝 w))
    (htest : (∫ v in (0:ℝ)..1, chi (act_admissible he hi p) (v*β) (V.act w) (V.act q)) ≠ 0) :
    ∀ᶠ i in atTop, deriv (independent η β ((A (φ i)).act p) (V.act p)
      ((A (φ i)).act q) (V.act q) (A (φ i)).T V.T) 0 ≠ 0 := by
  have hd : deriv (physical η β (V.act p) (V.act q) (V.act w)) 0 ≠ 0 := by
    intro hz
    apply htest
    rw [← derivative_eq he hi hy ht hσ hq hw,hz,Complex.zero_re]
  have hm := product_limit A hcon (act_admissible he hi p)
    (act_admissible he hi q) hq β hn hφ hw'
  filter_upwards [hm.eventually_ne hd] with i hi'
  exact fun heq => hi' (by simp [heq])

theorem own_response (he : η.h = toCfg k) (hi : Invariant V k)
    (hy : y ≠ 0) (ht : Test V k σ (V.act y)) (hσ : σ ≠ 0)
    (hV : V.cT ≠ 0) (hw : w ∈ Drude.center 𝔤 p) (hw' : 0 < p ⬝ᵥ w)
    (hn : ∃ k : ℕ, ∀ᶠ s in atTop, Fintype.card (ι s) ≤ (s+1)^k) (hcon : Concentrated A p φ)
    (hφ : StrictMono φ) (hm : Tendsto (perWidth A p ∘ φ) atTop (𝓝 w)) (β : ℝ) :
    V.act w ≠ 0 ∧ ∀ᶠ i in atTop, deriv (independent η β ((A (φ i)).act p) (V.act p)
      ((A (φ i)).act w) (V.act w) (A (φ i)).T V.T) 0 ≠ 0 := by
  have hv : V.act w ≠ 0 := by
    intro hz
    rw [act_injective hV hz,dotProduct_zero] at hw'
    exact lt_irrefl _ hw'
  have hns : ∀ z : ℂ, V.act w ≠ z • 1 := by
    intro z hz
    have ht := V.trace_act w
    rw [hz,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul] at ht
    have he := (mul_eq_zero.mp ht).resolve_right (by exact_mod_cast NeZero.ne d)
    exact hv (by rw [hz,he,zero_smul])
  have hc := commute_of_bracket (V:=V) (mem_centralizer.mp (Drude.center_le 𝔤 p hw))
  exact ⟨hv,nonzero_response A he hi hy ht hσ hw hw hn hcon hφ hm
    (integrated_positive _ (act_admissible he hi w) hc hns β).ne'⟩

end Gaps
end Kpz.Ballistic
