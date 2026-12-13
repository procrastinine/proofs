module

public import Kpz.Profile.WaveUniformFresh
public import Kpz.Profile.WaveSquareBeta

/-!
# Moments for a fresh line

The mixed term in the volume ratio follows from the second
moments of three projections. The projected mass on the larger
plane is the sum of the masses on the lower plane and on the
last direction. Squaring this identity gives the mixed term.
-/

@[expose] public section

noncomputable section

open Matrix Real ProbabilityTheory MeasureTheory Set

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {n k : ℕ} {X : Ξ → Fin n → ℂ}

def FrameLaw (ν : Measure Ξ) (X : Ξ → Fin n → ℂ) : Prop :=
  ∀ (a : ℕ), 0 < a → ∀ U : Matrix (Fin n) (Fin a) ℂ, Uᴴ * U = 1 →
    Square.BetaLaw ν (fun ξ => ∑ i, ‖(Uᴴ *ᵥ X ξ) i‖^2) a n

lemma mass_rayOf (x : Fin n → ℂ) (U : Matrix (Fin n) (Fin k) ℂ) :
    mass (rayOf x) U = ∑ i, ‖(Uᴴ *ᵥ x) i‖^2 := rfl

lemma FrameLaw.moments (h : FrameLaw ν X) {U : Matrix (Fin n) (Fin k) ℂ}
    (hu : Uᴴ * U = 1) :
    (∫ ξ, mass (rayOf (X ξ)) U ∂ν) = (k:ℝ)/n ∧
    Integrable (fun ξ => mass (rayOf (X ξ)) U ^ 2) ν ∧
    (∫ ξ, mass (rayOf (X ξ)) U ^ 2 ∂ν) = k*((k:ℝ)+1)/(n*((n:ℝ)+1)) := by
  rcases Nat.eq_zero_or_pos k with he|hp
  · subst k
    simp [mass]
  have hb := h k hp U hu
  exact ⟨hb.mean,(hb.moment 2).1,hb.square⟩

def lastFrame (W : PairFrame n k) :=
  W.submatrix id (fun _ : Fin 1 => Fin.last k)

lemma lastFrame_iso {W : PairFrame n k} (hw : Wᴴ * W = 1) :
    (lastFrame W)ᴴ * lastFrame W = 1 := by
  rw [lastFrame,conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    hw,submatrix_one _ (fun _ _ _ => Subsingleton.elim _ _)]

lemma lastFrame_mass (W : PairFrame n k) (v : Ray n) :
    mass v (lastFrame W) = coordinate v W := by
  rw [mass,Fin.sum_univ_one]
  rfl

lemma FrameLaw.mixed (h : FrameLaw ν X) (W : PairFrame n k) (hw : Wᴴ * W = 1) :
    (∫ ξ, coordinate (rayOf (X ξ)) W ∂ν) = 1/(n:ℝ) ∧
    (∫ ξ, coordinate (rayOf (X ξ)) W * mass (rayOf (X ξ)) (lowerFrame W) ∂ν)
      = k / ((n:ℝ)*(n+1)) := by
  obtain ⟨_,hi,he⟩ := h.moments hw
  obtain ⟨_,hi₁,he₁⟩ := h.moments (lowerFrame_iso hw)
  have hh := h.moments (lastFrame_iso hw)
  simp only [lastFrame_mass,Nat.cast_one] at hh
  refine ⟨hh.1,?_⟩
  let C := fun ξ => coordinate (rayOf (X ξ)) W
  let B := fun ξ => mass (rayOf (X ξ)) (lowerFrame W)
  have h₁ : (fun ξ => 2 * (C ξ * B ξ)) =
      (fun ξ => mass (rayOf (X ξ)) W ^ 2 - B ξ ^ 2 - C ξ ^ 2) := by
    funext ξ
    rw [sum_coordinate]
    unfold C B
    ring
  have h₂ : Integrable (fun ξ => mass (rayOf (X ξ)) W ^ 2 - B ξ ^ 2) ν := hi.sub hi₁
  have h₃ := congrArg (fun f => ∫ ξ, f ξ ∂ν) h₁
  dsimp only at h₃
  rw [integral_const_mul,integral_sub h₂ hh.2.1,integral_sub hi hi₁,he,he₁,hh.2.2] at h₃
  rw [Nat.cast_add,Nat.cast_one] at h₃
  change (∫ ξ, C ξ * B ξ ∂ν) = _
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [h₃]
  ring

theorem Coordinates.of_frameLaw {A : Ξ → ℝ} {V : Ξ → PairFrame n k} (h : FrameLaw ν X)
    (ha : Measurable A) (hi : Integrable A ν) (hv : ∀ i j, Measurable (fun ξ => V ξ i j))
    (hw : ∀ᵐ ξ ∂ν, (V ξ)ᴴ * V ξ = 1) (hx : Measurable X)
    (hu : ∀ᵐ ξ ∂ν, ∑ i, ‖X ξ i‖^2 = 1) (hind : IndepFun (input A V) X ν) :
    Coordinates ν A (fun ξ => coordinate (rayOf (X ξ)) (V ξ))
      (fun ξ => mass (rayOf (X ξ)) (lowerFrame (V ξ))) n k :=
  Coordinates.independent ha hi hv hw hx hu hind h.mixed


theorem Track.next_fresh {V W : Ξ → PairFrame n k} {a t : ℝ} {G : Ξ → SquareMatrix n}
    (prev : Track ν V a G t) (h : FrameLaw ν X)
    (hm : Measurable (weighted V a G t)) (hw : ∀ i j, Measurable (fun ξ => W ξ i j))
    (hc : ∀ᵐ ξ ∂ν, Carries (G ξ) (V ξ) (W ξ))
    (hx : Measurable X) (hu : ∀ᵐ ξ ∂ν, ∑ i, ‖X ξ i‖^2 = 1)
    (hind : IndepFun (input (weighted V a G t) W) X ν)
    {z : ℂ} (hs : Fine n k z.re) :
    Track ν V a (fun ξ => site (rayOf (X ξ)) z * G ξ) (t + clock n z.re) :=
  prev.next _ W _ (hu.mono fun _ hξ => rayOf_unit hξ) hc hs
    (Coordinates.of_frameLaw h hm prev.path.1.estimate.2.1 hw (hc.mono fun _ hξ => hξ.1) hx hu hind)

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
