import Kpz.Profile.WaveShiftLaw
import Kpz.Profile.WaveDisintegrate
import Kpz.Profile.WaveGenerator
import Kpz.Profile.WaveTime
import Kpz.Profile.WaveCyclicFull

/-!
# The translation and time coordinates of the tracial charge

The shift multiplier fixes the momentum coordinate, while the local
charge belongs to the domain of the physical generator. Its time
derivative supplies the frequency. Conditioning on momentum gives
the physical spectral law in almost every fibre.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {ρ : C(X,ℂ) →⋆ₐ[ℂ] (Hs d →L[ℂ] Hs d)}
  {f : C(X,ℂ)}


variable {Q : Matrix (Fin d) (Fin d) ℂ} {p : X → ℝ × Ω}

def normalizedProbe (q : Matrix (Fin d) (Fin d) ℂ) := ((Real.sqrt (chi q):ℂ)⁻¹) • q

lemma normalize_probe (hh : q.IsHermitian) (ht : trace q = 0) :
    ev q = qv (normalizedProbe q) 0 ∧ (normalizedProbe q).IsHermitian ∧
      trace (normalizedProbe q) = 0 := by
  unfold normalizedProbe
  refine ⟨?_,?_,?_⟩
  · rw [ev,qv,qv,loc_smul,emb_smul]
  · rw [Matrix.IsHermitian,Matrix.conjTranspose_smul,star_inv₀,Complex.star_def,
      Complex.conj_ofReal,hh.eq]
  rw [Matrix.trace_smul,ht,smul_zero]

set_option maxHeartbeats 600000 in
theorem charge_spectrum (D : CyclicSpectrum ρ (ev q) (brillouin ⊗ₘ κ) p)
    [IsProbabilityMeasure (cyclicLaw ρ (ev q))]
    (ht : trace q = 0) (hn : ev q = qv Q 0)
    (hi : ∀ f, InvariantSpace H0 (ρ f)) (hs : ρ f = ShL 1)
    (hu : ∀ x, ‖f x‖ = 1) (hk : ∀ x, (p x).1 = (f x).arg) :
    ∃ A : ChargeSpectrum Q κ, Function.Surjective A.transform ∧
      ∀ (g : C(X,ℂ)) (G : ℝ × Ω → ℂ), Measurable G →
      G ∘ p =ᵐ[cyclicLaw ρ (ev q)] g → Diagonal A (ρ g) G := by
  have hg (g : C(X,ℂ)) (G : ℝ × Ω → ℂ) (hG : Measurable G)
      (h : G ∘ p =ᵐ[cyclicLaw ρ (ev q)] g) :
      InvariantSpace (cyclicSpace ρ (ev q)) (ρ g) ∧
        ∀ v : cyclicSpace ρ (ev q), ∀ᵐ y ∂brillouin ⊗ₘ κ,
          D.transform ⟨ρ g v.val,cyclicSpace_invariant ρ (ev q) g _ v.2⟩ y =
            G y * D.transform v y :=
    ⟨cyclicSpace_invariant ρ (ev q) g,D.action hG h⟩
  have hp : Measurable (fun y : ℝ × Ω => Kpz.Setting.ph y.1 1) := by
    unfold Kpz.Setting.ph
    fun_prop
  have he : (fun y : ℝ × Ω => Kpz.Setting.ph y.1 1) ∘ p =ᵐ[cyclicLaw ρ (ev q)] (star f : C(X,ℂ)) := by
    filter_upwards with x
    rw [Function.comp_apply,hk,← ph_eq,← Fibre.conj_ph,phase_argument hu,
      ContinuousMap.star_apply,Complex.star_def]
  have hS : ρ (star f) = ShL (-1) := by rw [map_star,hs,shift_adjoint]
  have hstable : InvariantSpace (cyclicSpace ρ (ev q)) (ShL (-1)) :=
    hS ▸ cyclicSpace_invariant ρ (ev q) (star f)
  have hv : qv Q 0 ∈ cyclicSpace ρ (ev q) := hn ▸ cyclicSpace_generator ρ (ev q)
  have hz := hg _ _ hp he
  refine ⟨⟨cyclicSpace ρ (ev q),cyclicSpace_le ρ (ev q) (ev_mem_L0 ht).2 isClosed_H0 hi,
    cyclicSpace_closed _ _,hstable,hv,D.transform,?_,?_⟩,D.surjective,
    fun g G hG h => ⟨cyclicSpace_invariant _ _ g,D.action hG h⟩⟩
  · have hsub : (⟨qv Q 0,hv⟩ : cyclicSpace ρ (ev q)) =
        ⟨ev q,cyclicSpace_generator _ _⟩ := Subtype.ext hn.symm
    rw [hsub]
    exact D.normalized
  intro v
  have e : (⟨Sh (-1) v.val,hstable _ v.2⟩ : cyclicSpace ρ (ev q)) =
      ⟨ρ (star f) v.val,cyclicSpace_invariant _ _ _ _ v.2⟩ :=
    Subtype.ext (congrArg (fun T : Hs d →L[ℂ] Hs d => T v.val) hS.symm)
  rw [e]
  exact hz.2 v

theorem charge_frequency (D : CyclicSpectrum ρ (ev q) (brillouin ⊗ₘ κ) p)
    (ht : trace q = 0) (hi : Function.Injective ρ)
    (F : ℝ → C(X,ℂ)) (hF : ∀ t : ℝ, ρ (F t) = U t) :
    ∃ ω : ℝ × Ω → ℝ, Measurable ω ∧ ∀ t : ℝ, ∀ᵐ x ∂cyclicLaw ρ (ev q),
      Complex.exp ((t:ℂ) * ω (p x) * Complex.I) = F t x := by
  have h₀ : F 0 = 1 := by
    apply hi
    rw [hF,map_one]
    exact ContinuousLinearMap.ext (swapBond d).U_zero
  have hadd (s t : ℝ) : F (s + t) = F s * F t := by
    apply hi
    rw [map_mul,hF,hF,hF]
    exact ContinuousLinearMap.ext ((swapBond d).U_add s t)
  have hu (t : ℝ) (x : X) : ‖F t x‖ = 1 :=
    unitary_value ρ hi (by rw [hF]; exact (swapBond d).U_unitary t) x
  have h := (swapBond d).hasDerivAt_U ⟨_,(ev_mem_L0 ht).1⟩ 0
  apply D.frequency F h₀ hadd hu (w := U 0 (Complex.I • (swapBond d).Kfun (ev q)))
  simp_rw [hF]
  exact h

end Kpz.Profile.Cut
