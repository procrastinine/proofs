module

public import Squeezing.MixedPartialTrace

@[expose] public section

/-!
# Transfer from a Heisenberg return to the physical partial trace

The free field evolution is a unitary $U$. In the displacement
representation each component of the dressing $G$ is a multiplication
operator. The only dynamical input is that $U^*G_x^*U$ acts by the
inverse spin phase at a different coordinate. The field space can be
infinite-dimensional.
-/

noncomputable section
namespace Squeezing.Mixed

open ChainOperators Exchange MeasureTheory

variable {r N : ℕ} {i d : Fin r} {g : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {K : Op N}

/-- Apply the gauge, evolve the two uncoupled factors, and undo the
gauge. The spin starts in the polarized product and the field in $v$. -/
def dressed (G : Config N → E ≃ₗᵢ[ℂ] E) (U : E ≃ₗᵢ[ℂ] E) (v : E) (V : Op N)
    (x : Config N) : E :=
  (G x).symm (U (∑ y, (element V x y * plusX N y) • G y v))

/-- The displacement representation is normalized relative to the
initial field probability measure. The return is required only on
the gauge multipliers occurring in this finite spin calculation. -/
structure Return (S : E →ₗᵢ[ℂ] FieldL2 r N) (G : Config N → E ≃ₗᵢ[ℂ] E)
    (U : E ≃ₗᵢ[ℂ] E) (v : E) (i d : Fin r) (g : ℝ) : Prop where
  initial : ∀ y, ∀ᵐ u ∂projected r N vacuum, S (G y v) u = phase g (u i) y
  heisenberg : ∀ x w, ∀ᵐ u ∂projected r N vacuum,
    S (U.symm ((G x).symm (U w))) u = phase (-g) (u d) x * S w u

namespace Return

variable {S : E →ₗᵢ[ℂ] FieldL2 r N} {G : Config N → E ≃ₗᵢ[ℂ] E}
  {U : E ≃ₗᵢ[ℂ] E} {v : E}

theorem undo_field (h : Return S G U v i d g) (V : Op N) (x : Config N) :
    ∀ᵐ u ∂projected r N vacuum,
      S (U.symm (dressed G U v V x)) u = wave i d g V u x := by
  let c (y : Config N) := element V x y * plusX N y
  let w := ∑ y, c y • G y v
  filter_upwards [h.heisenberg x w,linear_combination_L2 S c (fun y => G y v),
    ae_all_iff.mpr h.initial] with u hs he hi
  change S (U.symm ((G x).symm (U w))) u = _
  rw [hs,wave_expansion]
  unfold w
  rw [he]
  simp only [hi,c]

theorem reduced (h : Return S G U v i d g) (V : Op N) :
    partialTrace (dressed G U v V) = reduction vacuum (wave i d g V) := by
  rw [←field_isometry U.symm.toLinearIsometry]
  exact partial_wave S _ i d g V (h.undo_field V)

theorem spin (h : Return S G U v i d g) (hd : i ≠ d)
    (hK : K.toLinearMap.IsSymmetric) (hx : Commute K (jx N)) (hz : Commute K (jz N))
    (t χ : ℝ) :
    partialTrace (dressed G U v (propagator (K+(χ:ℂ) • (jz N)^2) t)) =
      state N (Real.exp (-g^2/2)) (t*χ) := by
  rw [h.reduced,gaussian_spin hK hx hz hd]

end Return

end Squeezing.Mixed
