import Kpz.Profile.WaveSphereRepresentation
import Kpz.Profile.WaveSphereBrownian

/-!
# The potential of the Brownian reflection limit

Two one-dimensional products suffice to recover the limiting
spherical field and the potential of its current. An almost sure
event works simultaneously for all observation points, compact
rectangles and exponents below one half.
-/

noncomputable section

open scoped NNReal
open Real Matrix Filter Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator ProbabilityTheory

namespace Kpz.Profile.Sphere

open Steps Kpz.Profile.Sphere.Dyadic

namespace Dyadic

variable {n : ℕ} {C : Clifford n} {D : ℕ → Boundary n} {P Q : ℝ → ℂ → Mat C.I}

/-- Normalized factors at each point and pathwise approximation by
the finite sums of the edge currents. -/
structure SpectralLimit (C : Clifford n) (D : ℕ → Boundary n)
    (P Q : ℝ → ℂ → Mat C.I) : Prop where
  reconstruct : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
    ∃ Y : Frame.Rectangle C.I (3/2), Y.P.val = P s ∧ Y.Q.val = Q t ∧
      C.G (limit D s t) = Frame.field Y.P Y.R * C.G ((D 0).a.x 0) ∧
      HasDerivAt (Y.P.spectral Y.R) (potential C D s t) 0 ∧
      ∀ R' S', Frame.Exchange Y.P Y.Q R' S' →
        EqOn R'.val Y.R.val (disk (3/2)) ∧ EqOn S'.val Y.S.val (disk (3/2))
  algebra : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
    (potential C D s t)ᴴ = -potential C D s t ∧ trace (potential C D s t) = 0
  estimate : ∀ S γ : ℝ, 0 < γ → γ < 1/2 → ∃ L : ℝ, 0 < L ∧
    (∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S, ∀ s' ∈ Icc 0 S, ∀ t' ∈ Icc 0 S,
      ‖potential C D s t - potential C D s' t'‖ ≤ L * displacement γ s t s' t') ∧
    ∀ᶠ m in atTop, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S,
      ‖current C D s t m - potential C D s t‖ ≤ L * step m^γ

theorem spectral_limit (hstart : ∀ x y, (D x).a.x 0 = (D y).a.x 0)
    (hf : ∀ N : ℕ, ∀ p : ℚ, 0 < (p:ℝ) → (p:ℝ) < 1/2 →
      ∃ L : ℝ, 1 ≤ L ∧ Regular P p L N ∧ Regular Q p L N ∧
        ∀ᶠ m in atTop, Good C D P Q 15 p L N N m) : SpectralLimit C D P Q := by
  have h₀ := fun N => hf N (1/4) (by norm_num) (by norm_num)
  have hg : 0 < ((1/4:ℚ):ℝ) := by norm_num
  constructor
  · intro s t hs ht
    obtain ⟨N,hN⟩ := exists_nat_gt (max s t)
    obtain ⟨L,hL,hp,hq,hm⟩ := h₀ N
    obtain ⟨Y,hP,hQ,hG,_,hΦ,hU,_⟩ := representation hg hL hp hq hstart hm
      ⟨hs,(le_max_left _ _).trans hN.le⟩ ⟨ht,(le_max_right _ _).trans hN.le⟩
    exact ⟨Y,hP,hQ,hG,hΦ,hU⟩
  · intro s t hs ht
    obtain ⟨N,hN⟩ := exists_nat_gt (max s t)
    obtain ⟨L,hL,hp,hq,hm⟩ := h₀ N
    exact potential_algebra hg hL hp hq hstart hm
      ⟨hs,(le_max_left _ _).trans hN.le⟩ ⟨ht,(le_max_right _ _).trans hN.le⟩
  intro S γ hγ hγ'
  obtain ⟨N,hN⟩ := exists_nat_gt S
  obtain ⟨p,hp,hp'⟩ := exists_rat_btwn hγ'
  have h₁ := hγ.trans hp
  obtain ⟨L,hL,hP,hQ,hm⟩ := hf N p h₁ hp'
  have h₂ := zero_lt_one.trans_le hL
  have hc : 0 < sensitivity L := by unfold sensitivity; positivity
  have hsub : Icc (0:ℝ) S ⊆ Icc 0 N := Icc_subset_Icc_right hN.le
  refine ⟨sensitivity L*L*(N+2),by positivity,?_,?_⟩
  · intro s hs t ht s' hs' t' ht'
    refine (potential_holder h₁ hL hP hQ hstart hm (hsub hs) (hsub ht)
      (hsub hs') (hsub ht')).trans ?_
    rw [← mul_assoc,mul_assoc (sensitivity L*L)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (bound_displacement hp.le (by linarith) hγ.le (hsub hs) (hsub ht)
      (hsub hs') (hsub ht')).trans (mul_le_mul_of_nonneg_right
        (by linarith) (by unfold displacement; positivity))
  filter_upwards [current_rate h₁ hL hP hQ hstart hm] with m h
  intro s hs t ht
  refine (h _ (hsub hs) _ (hsub ht)).trans ?_
  rw [← mul_assoc,mul_comm (2:ℝ) L,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) N])
      (by positivity)) (Real.rpow_le_rpow_of_exponent_ge (step_pos _) (step_le _) hp.le)
      (Real.rpow_nonneg (step_pos _).le _) (by positivity)

end Dyadic

namespace Path

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ 𝒢 : Filtration ℝ mΩ} {n : ℕ} {X Y : Path Ω n} {a b : ℝ}

theorem Radial.spectral (hX : X.Radial μ ℱ a) (hY : Y.Radial μ 𝒢 b)
    (h : ∀ ω, X.x 0 ω = Y.x 0 ω) (C : Clifford n) :
    ∀ᵐ ω ∂μ, SpectralLimit C (X.rectangle Y h ω) (X.axis C ω) (Y.axis C ω) := by
  filter_upwards [hX.joint_axes hY h C] with ω hω
  exact spectral_limit (by intro x y; simp [rectangle,mesh,node]) hω

/-- The derivative of the reconstructed frame is the almost sure
limit of the signed skew currents along the two sides of a rectangle. -/
theorem Heat.spectral (hX : X.Heat μ ℱ a) (hY : Y.Heat μ 𝒢 b)
    (hn : 1 ≤ n) (h : ∀ ω, X.x 0 ω = Y.x 0 ω) (C : Clifford n) :
    ∀ᵐ ω ∂μ, SpectralLimit C (X.rectangle Y h ω) (X.axis C ω) (Y.axis C ω) :=
  (hX.radial hn).spectral (hY.radial hn) h C

end Path
end Kpz.Profile.Sphere
