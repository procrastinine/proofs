module

public import Squeezing.MixedSigns

@[expose] public section

/-!
# A Gaussian return with two additional independent binary rotations

Averaging the two sign arrays before and after the spin evolution
introduces a factor $\cos\theta\cos\eta$ in the final polarization.
In particular the angles $\theta$ and $-\theta$ give a factor
$\cos^2\theta$.
-/

noncomputable section
namespace Squeezing.Mixed

open ChainOperators Exchange

variable {r N : ℕ} {i d : Fin r} {g : ℝ} {K V : Op N}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def withSigns (Φ : Op N → Op N) (V : Op N) (θ η : ℝ) :=
  uniformMean fun b => uniformMean fun c =>
    Φ (binaryRotation η c * V * binaryRotation θ b)

theorem signs_channel (Φ : Op N → Op N) (A : Op N) (p : ℝ)
    (h : ∀ U, Commute U (jz N) → Φ U = dephase p (evolve U (dephase p A)))
    (hz : Commute V (jz N)) (θ η : ℝ) :
    withSigns Φ V θ η =
      dephase (Real.cos η*p) (evolve V (dephase (p*Real.cos θ) A)) := by
  have he (b c : Config N) : Φ (binaryRotation η c * V * binaryRotation θ b) =
      dephase p (evolve (binaryRotation η c)
        (evolve V (evolve (binaryRotation θ b) (dephase p A)))) := by
    rw [h _ (((binary_commutes η c).mul_left hz).mul_left (binary_commutes θ b)),
      evolve_product,evolve_product]
  unfold withSigns
  simp only [he,uniform_dephase,uniform_binary,uniform_evolve,dephase_compose]

theorem gaussian_signs (hK : K.toLinearMap.IsSymmetric)
    (hx : Commute K (jx N)) (hz : Commute K (jz N)) (hd : i ≠ d) (g t μ θ η : ℝ) :
    withSigns (fun V => reduction vacuum (wave i d g V)) (propagator K t * twist N μ) θ η =
      state N (Real.exp (-g^2/2) * Real.cos θ * Real.cos η) μ := by
  have hc : Commute (propagator K t * twist N μ) (jz N) :=
    (propagator_commutes hz t).mul_left (twist_commutes (Commute.refl _) μ).symm
  rw [signs_channel _ (projector (plusX N)) (Real.exp (-g^2/4))
    (fun U hu => (wave_density _ _ _ _ _).trans (vacuum_channel hu hd _ _)) hc]
  change output _ _ _ _ = _
  rw [exchange hK hx hz,show Real.exp (-g^2/4)*Real.cos θ*(Real.cos η*Real.exp (-g^2/4)) =
      Real.exp (-g^2/2)*Real.cos θ*Real.cos η by
    rw [show -g^2/2 = -g^2/4 + -g^2/4 by ring,Real.exp_add]
    ring]

namespace Return

variable {S : E →ₗᵢ[ℂ] FieldL2 r N} {G : Config N → E ≃ₗᵢ[ℂ] E}
  {U : E ≃ₗᵢ[ℂ] E} {v : E}

theorem signs (h : Return S G U v i d g) (hd : i ≠ d)
    (hK : K.toLinearMap.IsSymmetric) (hx : Commute K (jx N)) (hz : Commute K (jz N))
    (t χ θ : ℝ) :
    withSigns (fun V => partialTrace (dressed G U v V))
        (propagator (K+(χ:ℂ) • (jz N)^2) t) θ (-θ) =
      state N (Real.exp (-g^2/2) * Real.cos θ^2) (t*χ) := by
  rw [show (fun V => partialTrace (dressed G U v V)) =
      (fun V => reduction vacuum (wave i d g V)) from funext h.reduced,
    combined hz,gaussian_signs hK hx hz hd,Real.cos_neg,mul_assoc,←sq]

end Return

end Squeezing.Mixed
