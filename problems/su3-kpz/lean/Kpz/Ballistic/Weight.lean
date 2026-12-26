import Kpz.Ballistic.Polarization
import Kpz.ThermalOrder.ResidualPowers
import Kpz.ThermalPressure.CellVariance

/-!
# Ballistic weight without normalization by the susceptibility

A spin determines a local current even when the spin is zero. This
lets us define a quadratic form on all spin directions and relate
it to the normalized spectral measure whenever that measure is defined.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian

open Kpz.ThermalOrder MeasureTheory
namespace Drude

variable {η : Bond d} {β : ℝ} {ψ q : One d}
variable {N : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {k : Two d} {σ : ℝ} {y p v : Fin N → ℝ}

variable (G : GibbsLimit η β ψ)

def current (q : One d) : G.equilibrium.core :=
  ⟨G.form.embed (spinCurrent η q),_,rfl⟩

lemma current_add (q r : One d) : current G (q+r) = current G q + current G r := by
  have he : spinCurrent η (q+r) = spinCurrent η q + spinCurrent η r := by
    apply Subtype.ext
    change emb 0 2 (η.jcur2 (q+r)) = emb 0 2 (η.jcur2 q) + emb 0 2 (η.jcur2 r)
    rw [← emb_add]
    congr 1
    rw [Bond.jcur2,Bond.jcur2,Bond.jcur2,Lax.loc_add,Matrix.mul_add,Matrix.add_mul,
      ← smul_add]
    congr 1
    abel
  apply Subtype.ext
  change G.form.embed (spinCurrent η (q+r)) = _ + _
  rw [he,map_add]
  rfl

lemma current_smul (r : ℝ) (q : One d) : current G (r • q) = (r:ℂ) • current G q := by
  apply Subtype.ext
  change G.form.embed (spinCurrent η (r • q)) = (r:ℂ) • G.form.embed (spinCurrent η q)
  rw [← Complex.coe_smul,spinCurrent_smul,map_smul]

def weight : QuadraticForm ℝ (One d) :=
  form G.equilibrium (current G) (current_add G) (current_smul G)

theorem weight_eq (q : One d) :
    weight G q = (G.equilibrium.μ (G.form.embed (spinCurrent η q)) 0).real {0} :=
  value _ _ _ _ _

theorem nonnegative (q : One d) : 0 ≤ weight G q := by
  rw [weight_eq]
  exact measureReal_nonneg

lemma normalized (hc : η.Conserves q) (hp : 0 < G.susceptibility q) :
    ((G.charge q hc hp).spectrum.symm.I 0).real {0} =
      (G.susceptibility q)⁻¹ * weight G q := by
  change (symmetrize (G.charge q hc hp).spectrum.I 0).real {0} = _
  rw [mass_symmetrize _ _ (measurableSet_singleton _) (by ext x; simp),neg_zero,add_self_div_two,
    weight_eq,Charge.spectrum,G.charge_susceptibility]
  change (ENNReal.ofReal (G.susceptibility q)⁻¹ •
    G.equilibrium.μ (G.form.embed (spinCurrent η q)) 0).real {0} = _
  rw [measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le)]

theorem positive_iff (hc : η.Conserves q) (hp : 0 < G.susceptibility q) :
    0 < weight G q ↔ 0 < ((G.charge q hc hp).spectrum.symm.I 0).real {0} := by
  rw [normalized,mul_pos_iff_of_pos_left (inv_pos.mpr hp)]

theorem zero_of_subballistic (h : Subballistic η β ψ q) (hψ : Admissible η ψ) :
    weight (hψ.limit β) q = 0 := by
  obtain ⟨hp,hc,ht,hn,_,_,h₀,_⟩ := h
  let F := hψ.limit β
  have hχ := F.susceptibility_positive q ht hn
  have he : ((F.charge q hc hχ).spectrum.symm.I 0).real {0} = 0 := by
    change ((polarCharge η β hp.conserved hp.herm q hc ht hn).spectrum.symm.I 0 {0}).toReal = 0
    rw [h₀,ENNReal.toReal_zero]
  rw [normalized] at he
  exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero hχ.ne')

end Drude

end Kpz.Ballistic
