import Kpz.Ballistic.RankLower

/-!
# Detecting a direction by its integrated susceptibility

On the center, integration of the physical susceptibility against a
fixed nonzero direction gives a nonzero linear functional. Represent
it by a vector in the center. Any auxiliary family whose limiting
spin pairs nontrivially with that vector detects a positive atom.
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
variable {n : ℕ → ℕ} [∀ s, NeZero (n s)] (A : ∀ s, Rep 𝔤 (Fin (n s)))
    {w : Fin N → ℝ} {φ : ℕ → ℕ}
open Kpz.ThermalOrder.Boundary (rational_end chi integrated_positive)
open Kpz.ThermalRegister
variable {k : Two d} {σ : ℝ} {y : Fin N → ℝ}

lemma response_vector (he : η.h = toCfg k) (hi : Invariant V k)
    (hy : y ≠ 0) (ht : Test V k σ (V.act y)) (hσ : σ ≠ 0)
    (hq : q ∈ Drude.center 𝔤 p) (hv : V.act q ≠ 0) (β : ℝ) :
    ∃ z ∈ Drude.center 𝔤 p, z ≠ 0 ∧ ∀ w ∈ Drude.center 𝔤 p,
      z ⬝ᵥ w = ∫ v in (0:ℝ)..1, chi (act_admissible he hi p) (v*β) (V.act w) (V.act q) := by
  let Z := Drude.center 𝔤 p
  choose c hc hd using component Z
  let f (b : Fin N) := (deriv (physical η β (V.act p) (V.act q) (V.T b)) 0).re
  let z := ∑ b, f b • c b
  have hu := commute_of_bracket (V:=V) (mem_centralizer.mp (Drude.center_le _ _ hq))
  have hz (w) (hw : w ∈ Z) : z ⬝ᵥ w =
      ∫ v in (0:ℝ)..1, chi (act_admissible he hi p) (v*β) (V.act w) (V.act q) := by
    rw [← derivative_eq he hi hy ht hσ hq hw,
      (physical_deriv hu.symm (act_admissible he hi p) (act_admissible he hi q) β V w).deriv]
    simp only [z,f,sum_dotProduct,smul_dotProduct,smul_eq_mul,Complex.re_sum,
      Complex.re_ofReal_mul]
    exact sum_congr rfl fun b _ => by rw [hd b w hw,mul_comm]
  refine ⟨z,Z.sum_mem fun b _ => Z.smul_mem _ (hc b),?_,hz⟩
  have hns : ∀ a : ℂ, V.act q ≠ a • 1 := by
    intro a ha
    have h := V.trace_act q
    rw [ha,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul] at h
    have he' := (mul_eq_zero.mp h).resolve_right (by exact_mod_cast NeZero.ne d)
    exact hv (by rw [ha,he',zero_smul])
  have h := integrated_positive (act_admissible he hi p) (act_admissible he hi q) hu hns β
  rw [← hz q hq] at h
  exact fun h₀ => by rw [h₀,zero_dotProduct] at h; exact h.false

theorem detect (he : η.h = toCfg k) (hi : Invariant V k)
    (hy : y ≠ 0) (ht : Test V k σ (V.act y)) (hσ : σ ≠ 0)
    (hq : q ∈ Drude.center 𝔤 p) (hv : V.act q ≠ 0) (hw : w ∈ Drude.center 𝔤 p)
    (hn : ∃ k : ℕ, ∀ᶠ s in atTop, n s ≤ (s+1)^k)
    (hl : ∀ᶠ s in atTop, ∃ (J : Type) (_ : Fintype J)
      (S : PairSpectrum (A s) V J) (r : J) (z : ℝ → J → ℂ), S.Labels r z)
    (hm : Tendsto (perWidth (singles A) p) atTop (𝓝 w))
    (htest : (∫ v in (0:ℝ)..1, chi (act_admissible he hi p) (v*β) (V.act w) (V.act q)) ≠ 0) :
    0 < Drude.spin (act_admissible he hi p) β V q := by
  have hder := nonzero_response (singles A) he hi hy ht hσ hq hw
    (by simpa only [Fintype.card_fin] using hn)
    (singles_concentrated A (trace_constant hv) id p) strictMono_id hm htest
  obtain ⟨i,⟨J,_,S,r,z,h⟩,hi'⟩ := (hl.and hder).exists
  have hc := mem_centralizer.mp (Drude.center_le 𝔤 p hq)
  refine (Drude.spin_positive_iff _ _ (act_admissible he hi q).conserved hv).mpr ?_
  exact spectral_ballistic he hi hy ht hσ h hc (commute_of_bracket hc).symm hv hi'

end Gaps

end Kpz.Ballistic
