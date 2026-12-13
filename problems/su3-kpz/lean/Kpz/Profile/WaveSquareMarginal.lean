module

public import Kpz.Profile.WaveSquareRetained

/-!
# Marginal laws of projection matrices

The probability space for a change of basis can contain many dependent
frames. Comparing the distribution of the entries one block at a time
preserves the residual-length law of every retained column.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} {a D : ℕ} {Y : Ω → ℝ} {Z : Ξ → ℝ}

theorem BetaLaw.of_map (h : BetaLaw μ Y a D) (hm : Measurable Z)
    (he : ν.map Z = μ.map Y) : BetaLaw ν Z a D := by
  refine ⟨h.positive,h.size,hm,fun ha => ?_,fun hd => he.trans (h.distribution hd)⟩
  have hs : MeasurableSet {x : ℝ | x = 1} := measurableSet_singleton _
  rw [← ae_map_iff hm.aemeasurable hs,he,ae_map_iff h.measurable.aemeasurable hs]
  exact h.full ha

namespace Rotation

variable {n p d : ℕ}

def entries (B : Ω → Matrix (Fin n) (Fin p) ℂ) (ω : Ω) (i : Fin n) (j : Fin p) : ℂ :=
  B ω i j

structure Marginal (μ : Measure Ω) (B : Ω → Matrix (Fin n) (Fin p) ℂ) (d : ℕ) : Prop where
  measurable : Measurable (entries B)
  law : ∃ (W : Matrix (Fin d) (Fin n) ℂ) (V : Matrix (Fin d) (Fin p) ℂ),
    Wᴴ*W = 1 ∧ Vᴴ*V = 1 ∧
    μ.map (entries B) = (haar d).map (entries (overlap W V))

variable {B : Ω → Angular.SquareMatrix n}

theorem Marginal.retained (h : Marginal μ B d) (hn : n ≤ d)
    (j : ℕ) (hj : j < n) (i : Fin (n-j)) :
    BetaLaw μ (fun ω => (Angular.inverseEntry (B ω) j i)⁻¹)
      (j+1) (d-(n-j)+1) := by
  obtain ⟨W,V,hw,hv,he⟩ := h.law
  let f : (Fin n → Fin n → ℂ) → ℝ := fun t => (Angular.inverseEntry (Matrix.of t) j i)⁻¹
  have hf : Measurable f := by
    exact gram_measurable
      ((continuous_matrixOf.mpr continuous_id).matrix_mul
        (continuous_const (y:=Angular.frame (Nat.sub_le n j)))) i
  have hm : Measurable (entries (overlap W V)) := by
    apply Measurable.of_eval
    intro r
    apply Measurable.of_eval
    intro s
    exact ((continuous_overlap W V).matrix_elem r s).measurable
  apply (Rotation.retained W V hw hv hn j hj i).of_map (hf.comp h.measurable)
  change μ.map (f ∘ entries B) = (haar d).map (f ∘ entries (overlap W V))
  rw [← Measure.map_map hf h.measurable,he,← Measure.map_map hf hm]

end Rotation

end Kpz.Profile.UniformColour.Certificate.Square
