module

public import Quench.Thermal.Towers.Testing

/-!
# Extending the spacelike tests

A response vanishing for the shifted sinc functions continues to
vanish after taking finite linear combinations and dominated limits.
The same argument works for each angular variable separately.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

namespace Samples

variable {o : Offsets} {ν μ : Matrix} {v d e C : ℝ} {K U H : ℝ → ℝ}
    (h : Samples o ν μ v)

include h

theorem low : Moment ν (powWeight v) :=
  h.lower.radial_moment h.exponent.1.le h.lowerSum

theorem high : Moment μ (powWeight v) :=
  h.upper.radial_moment h.exponent.1.le h.upperSum

theorem lt : v < 1 := h.exponent.2.trans o.B_mem.2

theorem symm (d e : ℝ) (K U : ℝ → ℝ) :
    response o ν μ d e K U = response o ν μ e d U K := by
  rw [response,response,h.lower.pair_symm,h.upper.pair_symm]

theorem add (hK : o.Valid v K) (hU : o.Valid v U) (hH : o.Valid v H) (d e : ℝ) :
    response o ν μ d e (fun z => K z + U z) H =
      response o ν μ d e K H + response o ν μ d e U H := by
  unfold response
  rw [h.lower.pair_add h.low hK hU o.low d (hH.read o.low e),
    h.upper.pair_add h.high hK hU o.high d (hH.read o.high e)]
  ring

omit h in
theorem scale (o : Offsets) (ν μ : Matrix) (K H : ℝ → ℝ) (c d e : ℝ) :
    response o ν μ d e (fun z => c * K z) H = c * response o ν μ d e K H := by
  unfold response
  rw [pair_scale,pair_scale,mul_add]

theorem limit {F : ℕ → ℝ → ℝ} (hb : ∀ n, o.Decay v (F n) C)
    (hl : ∀ i z, o.Frequency i z → Tendsto (fun n => F n z) atTop (𝓝 (K z)))
    (hu : o.Valid v U) (d e : ℝ) :
    Tendsto (fun n => response o ν μ d e (F n) U) atTop (𝓝 (response o ν μ d e K U)) :=
  (h.lower.read_limit h.low hb hl o.low d (hu.read o.low e)).add
    (h.upper.read_limit h.high hb hl o.high d (hu.read o.high e))

theorem extend_left (hK : o.Generated v K) (hu : o.Valid v U)
    (h0 : ∀ a, response o ν μ d e (Offsets.raw a) U = 0) :
    response o ν μ d e K U = 0 := by
  induction hK with
  | basic a => exact h0 a
  | add hk hg h1 h2 => rw [h.add (hk.valid h.lt.le) (hg.valid h.lt.le) hu,h1,h2,add_zero]
  | scale c _ ih => rw [scale,ih,mul_zero]
  | limit _ _ hb hl ih =>
    exact tendsto_nhds_unique (h.limit hb hl hu d e) (tendsto_const_nhds.congr fun n => (ih n).symm)

theorem extend (hK : o.Generated v K) (hu : o.Generated v U)
    (h0 : ∀ a b, response o ν μ d e (Offsets.raw a) (Offsets.raw b) = 0) :
    response o ν μ d e K U = 0 := by
  refine h.extend_left hK (hu.valid h.lt.le) fun a => ?_
  rw [h.symm]
  refine h.extend_left hu (o.raw_valid h.lt.le a) fun b => ?_
  rw [h.symm,h0]

end Samples

end Quench.Tower
end
