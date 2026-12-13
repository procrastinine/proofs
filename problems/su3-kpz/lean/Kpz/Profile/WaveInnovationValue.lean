import Kpz.Profile.WaveInnovation

/-!
# A polynomial identity on the charge law

The gradient of a cut difference multiplies the innovation by the
translation chord. The other factor is a polynomial in the spectral
parameter and stays away from zero on the physical strip.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


def momentumFactor (W e : ℂ) := e + (1-e)*W

namespace ChargeSpectrum

variable {D : ChargeSpectrum q κ} {b x : Hs d} {F : ℝ × Ω → ℂ}

lemma innovation_mem (W : ℂ) (hb : b ∈ D.space) : innovation W b ∈ D.space :=
  D.space.sub_mem (D.space.smul_mem _ hb) (D.space.smul_mem _ (D.shift _ hb))

lemma innovation_value (W : ℂ) (hb : b ∈ D.space) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient (innovation W b) p =
      momentumFactor W (Abel.phase p.1) * D.coefficient b p := by
  have ht : ∀ᵐ p ∂brillouin ⊗ₘ κ,
      D.coefficient (Sh (-1) b) p = Abel.phase p.1 * D.coefficient b p := by
    rw [D.coefficient_of_mem (D.shift _ hb),D.coefficient_of_mem hb]
    exact D.translate ⟨b,hb⟩
  rw [innovation,map_sub,map_smul,map_smul]
  filter_upwards [ht,Lp.coeFn_sub (W • D.coefficient b) ((W-1) • D.coefficient (Sh (-1) b)),
    Lp.coeFn_smul W (D.coefficient b),Lp.coeFn_smul (W-1) (D.coefficient (Sh (-1) b))]
    with p hp hsub hw hv
  rw [hsub,Pi.sub_apply,hw,hv,Pi.smul_apply,Pi.smul_apply,hp,
    smul_eq_mul,smul_eq_mul,momentumFactor]
  ring

theorem innovation_balance (W : ℂ) (hx : x ∈ D.space) (hb : b ∈ H0)
    (he : qv q 0 - x = b - Sh (-1) b)
    (hf : ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient x p = F p) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ, momentumFactor W (Abel.phase p.1) * (1-F p) =
      (1-Abel.phase p.1) * D.coefficient (innovation W b) p := by
  have hn : ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient (qv q 0) p = 1 := by
    rw [D.coefficient_of_mem D.charge]
    exact D.normalized
  have hm := gradient_mem hx D.charge hb he
  filter_upwards [gradient_value (G := fun _ => 1) hx D.charge hb he hf hn,innovation_value W hm]
    with p hp h
  rw [h,hp]
  ring

end ChargeSpectrum
end Kpz.Profile.Cut
