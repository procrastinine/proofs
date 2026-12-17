import Kpz.ThermalCurrent.LaxCut
import Kpz.ThermalTransport.TrainCost
import Kpz.LaxFamily.Mixed

/-!
# Size of the end interaction for thermal sweeps

The energy identity has a coefficient that can be retained before
extracting an existence statement. For a two-eigenvalue gate it is
the reciprocal of the spectral normalization.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.Train

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  {d : ℕ} [NeZero d] {η : Bond d} {R : Gate α d}

theorem of_gate_rate {h : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} {w : ℝ}
    (hη : η.h = toCfg h)
    (hS : Complex.I • (emb23 (ι := α) h * (emb13 (κ := Fin d) R.R * emb12 (κ' := Fin d) R.R)
        - (emb13 (κ := Fin d) R.R * emb12 (κ' := Fin d) R.R) * emb23 h)
      = (w : ℂ) • (emb12 (κ' := Fin d) R.R - emb13 (κ := Fin d) R.R)) :
    ∃ T : Train η R, T.B = |w| :=
  ⟨⟨fun n b => interaction R w (endSite b n), |w|, fun _ _ => interaction_term _ _ _,
    fun n => herm_slide R.Ug_unitary.2 R.Ug_unitary.1 (free_herm η)
      (slide_of_tel (R.tel_full η hη hS 0 n))⟩,rfl⟩

end Kpz.ThermalTransport.Train

namespace Kpz.ThermalCurrent

variable {N d : ℕ} [NeZero d] {η : Bond d}

variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {s : ℕ} (F : LaxData S ι)
    (h₁ : F.R1) (hs : 1 ≤ s) (u : ℝ)

theorem lax_train [Nonempty (ι s)] (he : η.h = toCfg S.h) (h₂ : F.R2) :
    ∃ T : Train η (laxGate F h₁ s hs u), T.B = (Real.sqrt (u^2+F.W s))⁻¹ := by
  let r := (Real.sqrt (u^2+F.W s))⁻¹
  have hr : 0 ≤ r := by unfold r; positivity
  suffices h : ∃ T : Train η (laxGate F h₁ s hs u), T.B = |r| by
    rwa [abs_of_nonneg hr] at h
  apply Train.of_gate_rate he
  have h₀ : F.R s u = (r:ℂ) • F.L s u := by rw [LaxData.R]; simp [r]
  rw [laxGate_R, h₀, emb12_smul', emb13_smul', smul_mul_assoc, mul_smul_comm,
    mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← smul_sub,
    ← smul_sub, smul_comm Complex.I, smul_comm Complex.I, h₂ s hs u, ← smul_sub]

theorem lax_train_eventually (he : η.h = toCfg S.h) (h₂ : F.R2) (h₈ : F.R8)
    [∀ j, Nonempty (ι j)] :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in Filter.atTop, ∀ (hs : 1 ≤ s) (u : ℝ),
      ∃ T : Train η (laxGate F h₁ s hs u), T.B * s ≤ C := by
  obtain ⟨σ,Γ,K,hσ,_,hg⟩ := h₈
  refine ⟨(Real.sqrt (σ^2/2))⁻¹,by positivity,?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (2*|K|/σ^2))]
    with s hs hk hs' u
  obtain ⟨T,hT⟩ := lax_train F h₁ hs' u he h₂
  have hw := (W_ge_of_growth hσ (hg s hs).1 hk).trans (le_add_of_nonneg_left (sq_nonneg u))
  refine ⟨T,?_⟩
  rw [hT, inv_mul_le_iff₀ (Real.sqrt_pos.mpr (lax_W_pos F h₁ hs u)),
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hl := Real.sqrt_le_sqrt hw
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_comm] at hl

end Kpz.ThermalCurrent
