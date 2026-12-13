import Kpz.Profile.WaveAbelSpectrum
import Kpz.Profile.LimitProjection

/-!
# Charge transport and the spectral density of a cut

For any gate conserving a charge, its action at one lattice site
changes that charge by the discrete gradient of the charge transported
across the cut. To recover a density estimate for a difference of gates
it suffices that the two transported site vectors are in the spectral
space. No joint diagonalization of the gates on other vectors is needed.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

lemma gate_gradient (G : Gate α d) {Q : Matrix α α ℂ}
    (hc : Commute G.R (auxHom α (Fin d) Q + siteHom α (Fin d) q)) :
    qv q 0 - G.Trow (qv q 0) = G.bn Q 0 - Sh (-1) (G.bn Q 0) := by
  rw [G.Trow_qv_of_comm hc,zero_sub,bn_translate G Q (-1)]
  abel

namespace ChargeSpectrum

variable {D : ChargeSpectrum q κ} {x y z : Hs d} {F G : ℝ × Ω → ℂ}

lemma gradient_mem (hx : x ∈ D.space) (hy : y ∈ D.space)
    (hz : z ∈ H0) (he : y - x = z - Sh (-1) z) : z ∈ D.space := by
  apply of_gradient D.centered D.closed D.shift hz
  rw [← he]
  exact D.space.sub_mem hy hx

lemma gradient_value (hx : x ∈ D.space) (hy : y ∈ D.space)
    (hz : z ∈ H0) (he : y - x = z - Sh (-1) z)
    (hf : ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient x p = F p)
    (hg : ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient y p = G p) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ, G p - F p = (1-Abel.phase p.1) * D.coefficient z p := by
  have hm := gradient_mem hx hy hz he
  have ht : ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient (Sh (-1) z) p =
      Abel.phase p.1 * D.coefficient z p := by
    rw [D.coefficient_of_mem (D.shift _ hm),D.coefficient_of_mem hm]
    exact D.translate ⟨z,hm⟩
  have hs := Lp.coeFn_sub (D.coefficient y) (D.coefficient x)
  rw [← map_sub,he,map_sub] at hs
  filter_upwards [hf,hg,ht,hs,Lp.coeFn_sub (D.coefficient z)
      (D.coefficient (Sh (-1) z))] with p hpf hpg hpt hps hpz
  have h := hps.symm.trans hpz
  rw [Pi.sub_apply,Pi.sub_apply,hpg,hpf,hpt,← one_sub_mul] at h
  exact h

variable [IsMarkovKernel κ]

lemma gradient_density (hx : x ∈ D.space) (hy : y ∈ D.space)
    (hz : z ∈ H0) (he : y - x = z - Sh (-1) z)
    (hf : ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient x p = F p)
    (hg : ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient y p = G p) :
    ∀ᵐ k ∂brillouin,
      Integrable (fun w => ‖G (k,w) - F (k,w)‖^2) (κ k) ∧
      ∫ w, ‖G (k,w) - F (k,w)‖^2 ∂κ k = Dk k ^ 2 * D.density z k := by
  have hi : Integrable (fun p => ‖D.coefficient z p‖^2) (brillouin ⊗ₘ κ) :=
    MemLp.integrable_norm_pow (p := 2) (by norm_num; exact Lp.memLp _) two_ne_zero
  have hv := gradient_value hx hy hz he hf hg
  filter_upwards [Measure.ae_ae_of_ae_compProd hv,
    ((Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi).1] with k hk hki
  have hb : (fun w => ‖G (k,w) - F (k,w)‖^2) =ᵐ[κ k]
      fun w => Dk k ^ 2 * ‖D.coefficient z (k,w)‖^2 := by
    filter_upwards [hk] with w hw
    rw [hw,norm_mul,Abel.phase_gap,mul_pow]
  refine ⟨(hki.const_mul _).congr hb.symm,?_⟩
  rw [integral_congr_ae hb,integral_const_mul]
  rfl

theorem gradient_estimate (hx : x ∈ D.space) (hy : y ∈ D.space)
    (hz : z ∈ H0) (he : y - x = z - Sh (-1) z)
    (hf : ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient x p = F p)
    (hg : ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient y p = G p)
    {ρ B : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hb : ∀ n, ‖⟪z,averaged z n⟫_ℂ‖ ≤ B/(1+ρ)^n) :
    ∀ᵐ k ∂brillouin, Dk k ^ 2 ≤ ρ →
      Integrable (fun w => ‖G (k,w) - F (k,w)‖^2) (κ k) ∧
      ∫ w, ‖G (k,w) - F (k,w)‖^2 ∂κ k ≤ Dk k ^ 2 * (16*π*B/ρ) := by
  filter_upwards [gradient_density hx hy hz he hf hg,
    density_bound (gradient_mem hx hy hz he) hρ hρ' hb] with k hk hk' h
  exact ⟨hk.1,hk.2.trans_le (mul_le_mul_of_nonneg_left (hk' h) (sq_nonneg _))⟩

end ChargeSpectrum
end Kpz.Profile.Cut
