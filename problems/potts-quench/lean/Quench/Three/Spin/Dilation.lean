module

public import Quench.Three.Dilation.AngularCharge
public import Quench.Three.Line.Normalize

/-!
# Regular variation of the lowest magnetic spectral weight

A common reference length and a common angular cutoff select the
same radial coefficient at every logarithmic scale. Its explicit
vacuum value determines the exponent of the transition weight
between the exact ground level and the exact first excited level.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Filter Topology Real SpinTorus FK Spectral RowSpectrum
open Quench.Potts.Three.Modular Quench.Potts.Three.Magnetic.Dilation
open Contact (Ratio)

local notation "γ₀" => (26/25:ℝ)
local notation "η₀" => (4/15:ℝ)

variable {f : Colour → ℝ} {p r : ℝ}
  {ι : Type} {l : Filter ι} {v : Ultrafilter ι} {N M : ι → ℕ}
  [∀ i, NeZero (N i)] [∀ i, NeZero (M i)]
  {S : ∀ i, RowSpectrum Colour (N i)} {T : ∀ i, RowSpectrum Colour (M i)}

theorem Dilation.Scale.invariant {w w' : Weights} {a b : ℝ}
    (h : Scale v N S f 0 w a) (h' : Scale v N T f r w' b) :
    (exp r)^η₀ * (b*w' (origin,bottom 2)) = w (origin,bottom 2) := by
  let u := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hu : (u : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  obtain ⟨H,hH⟩ := annular_family h.centered h.unit h.reference hu
  have h₀ : Admits v N f 0 w a := ⟨N,_,S,h⟩
  have h₁ : Admits v N f r w' b := ⟨M,_,T,h'⟩
  have he := annular_constant h.centered h.unit h.reference hu H hH r
  rw [(hH h₁).vacuum hu h₁,(hH h₀).vacuum hu h₀,h.unit_factor rfl,exp_zero,Real.one_rpow,
    one_mul,one_mul] at he
  exact mul_right_cancel₀ (by positivity : π*(2*π)^(-η₀) ≠ 0) (Complex.ofReal_injective he)

theorem mass_regular (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hn : Tendsto N l atTop) (hr : Tendsto (fun i => (M i:ℝ)/N i) l (𝓝 p))
    (hp : 0 < p) (ho : ∀ i, (S i).Orthonormal) (ht : ∀ i, (T i).Orthonormal) :
    Tendsto (fun i => magneticMass (T i) f / magneticMass (S i) f) l (𝓝 (p^(-η₀))) := by
  rw [tendsto_iff_ultrafilter]
  intro v hl
  have hn' := hn.mono_left hl
  have hx : Ratio v N N (exp 0) := by rw [exp_zero];exact ratio_self hn'
  have hy : Ratio v M N (exp (log p)) := by rw [exp_log hp];exact hr.mono_left hl
  obtain ⟨w,a,h⟩ := scale_exists hf hv hn' hx ho
  obtain ⟨w',b,h'⟩ := scale_exists hf hv hn' hy ht
  have he := h.invariant h'
  rw [exp_log hp] at he
  have hu := h.mass_limit
  rw [h.unit_factor rfl,one_mul] at hu
  have hv' := h'.mass_limit.div hu h.primary.ne'
  have hd : b*w' (origin,bottom 2) / w (origin,bottom 2) = p^(-η₀) := by
    rw [Real.rpow_neg hp.le,div_eq_iff (show w (origin,bottom 2) ≠ 0 from h.primary.ne'),
      ← he,inv_mul_cancel_left₀ (by positivity)]
  change Tendsto _ _ (𝓝 (b*w' (origin,bottom 2) / w (origin,bottom 2))) at hv'
  rw [hd] at hv'
  exact hv'.congr fun i => div_div_div_cancel_right₀ (h.positive i).ne' _ _

/-- Compare the squared one-site spin transitions between the two
lowest energies at any two comparable system sizes. -/
theorem doublet_regular (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hn : Tendsto N l atTop) (hr : Tendsto (fun i => (M i:ℝ)/N i) l (𝓝 p))
    (hp : 0 < p) (ho : ∀ i, (S i).Orthonormal) (ht : ∀ i, (T i).Orthonormal) :
    Tendsto (fun i => doubletWeight (T i) f / doubletWeight (S i) f) l (𝓝 (p^(-η₀))) := by
  refine (mass_regular hf hv hn hr hp ho ht).congr' ?_
  filter_upwards [hn.eventually mass_eq_doublet,(ratio_large hn hr hp).eventually mass_eq_doublet]
    with i hi hi'
  rw [hi,hi']

end Quench.Potts.Three.Magnetic
