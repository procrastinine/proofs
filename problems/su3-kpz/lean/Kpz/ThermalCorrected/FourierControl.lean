import Kpz.ThermalCorrected.LagError
import Kpz.ThermalTransport.State

/-!
# Momentum resolution of a short central wave

Exponential clustering outside the propagation cone bounds the
omitted lags. With propagation radius r and wave length N, the
weighting of the shorter lags costs at most a constant times r²/N,
uniformly in momentum.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.Yangian.Periodic

def lag (G : GibbsLimit η β) (J : Two d) (k t : ℝ) (x : ℤ) :=
  ph k x * G.bondPair J J t x

theorem same_local {ζ : Bond d} (he : η.h = ζ.h) (G : GibbsLimit η β)
    (F : GibbsLimit ζ β) (J : Two d) (t : ℝ) (x : ℤ) :
    G.bondPair J J t x = F.bondPair J J t x := by
  have hh (n : ℕ) : chainH η n = chainH ζ n := by
    simp only [chainH,Bond.HZ,Bond.bondF,he]
  exact tendsto_nhds_unique_of_eventuallyEq (G.tendsto_bondPair J J t x)
    (F.tendsto_bondPair J J t x)
    (Eventually.of_forall fun n => by simp only [openPair,hh])

theorem comparison (η : Bond d) (β : ℝ) :
    ∃ h : Two d, ∃ hh : hᴴ = h, η.h = toCfg h ∧ Nonempty (Comparison hh β) := by
  let f := reindexAlgEquiv ℂ ℂ (cfgEquiv d)
  let h := f.symm η.h
  have he : toCfg h = η.h := f.apply_symm_apply _
  have hh : hᴴ = h := by
    apply f.injective
    change toCfg hᴴ = toCfg h
    rw [← toCfg_conjTranspose,he,η.herm]
  exact ⟨h,hh,he.symm,Comparison.exists_comparison hh β⟩

theorem lag_control (G : GibbsLimit η β) (J : Two d) (hj : Jᴴ = J) :
    ∃ S C ρ : ℝ, 0 < S ∧ 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ (r N : ℕ), 1 ≤ r → 0 < N → ∀ k t : ℝ, 0 ≤ t → S*t ≤ r →
      ‖(∑ i ∈ range N, ∑ j ∈ range N, lag G J k t ((j:ℤ)-i)) / (N:ℂ) -
        G.equilibrium.phi (G.form.embed (bondDensity J)) (G.form.embed (bondDensity J)) k t‖ ≤
        C * ((r:ℝ)^2/N + ρ^r) := by
  obtain ⟨h,hh,he,⟨D⟩⟩ := comparison η β
  let G₀ := GibbsLimit.canonical (openBond hh) β
  let B := ‖G.form.embed (bondDensity J)‖^2
  let C₁ := D.outsideCost J J * geomMass D.rate
  have h₁ : 0 ≤ C₁ := mul_nonneg (D.outside_nonneg ..) (geomMass_nonneg D.rate_positive.le)
  have h₂ : 0 ≤ B := sq_nonneg _
  let C := 64^2*B + C₁ + 1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨_,C,_,speedFor_pos D.pos,hc,D.rate_pos,D.upper,?_⟩
  intro r N hr hn k t ht hv
  let g := lag G J k t
  have hs : Summable g := G.equilibrium.summable_phi
    (G.embed_local (bondDensity J)) (G.embed_local (bondDensity J)) k t
  have hb (x : ℤ) : ‖g x‖ ≤ B := by
    unfold g lag
    rw [norm_mul,norm_ph,one_mul,GibbsLimit.bondPair]
    apply (norm_inner_le_norm _ _).trans_eq
    change _ * ‖G.equilibrium.T _ (G.equilibrium.U t _)‖ = _
    rw [LinearIsometry.norm_map,G.equilibrium.group.norm_map]
    exact (sq _).symm
  have hp (x : ℤ) (hx : x ∉ univ.map (separation (r*64))) :
      ‖g x‖ ≤ D.outsideCost J J * D.ρ^r * D.rate^x.natAbs := by
    have ho := D.bound_omitted G₀ J J hj (by omega : 64 ≤ r*64) hx ht (by simpa using hv)
    unfold g lag
    rw [norm_mul,norm_ph,one_mul,same_local
      (ζ:=openBond hh) he G G₀]
    simpa using ho
  have hρ := D.rate_pos
  refine (lag_bound g hn (r*64) hs hb (mul_nonneg (D.outside_nonneg ..) (by positivity))
    D.rate_positive.le D.rate_lt hp).trans ?_
  push_cast
  calc
    _ = (64^2 * B) * ((r:ℝ)^2/N) + C₁ * D.ρ^r := by unfold C₁; ring
    _ ≤ C * ((r:ℝ)^2/N + D.ρ^r) := by
      rw [mul_add C]
      gcongr <;> unfold C <;> linarith

end Kpz.ThermalTransport.FiniteRow
