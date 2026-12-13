module

public import Squeezing.GraphEnergyTorusBorder
public import Squeezing.GraphEnergyTorusCrossing

@[expose] public section

/-!
# The full power-law interval through the marginal exponent

At every exponent from zero to the spatial dimension the Gibbs
transition and exact mixed-product matching have the same formulas.
The self-consistent product stays concentrated on the same radius
at every time, including times that diverge with system size.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Torus
open Finset

open ChainOperators GraphDynamics Conjecture GuardHilbert HybridGibbs Filter MeanField
open Mixed
open scoped Topology

variable {d : ℕ} {p J Jz s m β : ℝ}

theorem weak_gap {n L : ℕ → ℕ} [∀ k, NeZero (L k)]
    (e : ∀ k, Fin (n k+2) ≃ Point d (L k)) (hn : Tendsto n atTop atTop)
    (hd : 0 < d) (hp : 0 ≤ p) (hr : p ≤ d) :
    ∃ S c M, WeakGap (n:=fun k => n k+2) (fun k => profile (e k) p) S c M := by
  rcases hr.eq_or_lt with h|h
  · subst p
    exact ⟨_,_,_,borderline e hn hd⟩
  exact ⟨_,_,_,(diffuse e hn hd hp h).weakGap (gap_pos hd h) (gap_lt d p).le⟩

theorem diffuse_le {n L : ℕ → ℕ} [∀ k, NeZero (L k)]
    (e : ∀ k, Fin (n k+2) ≃ Point d (L k)) (hn : Tendsto n atTop atTop)
    (hd : 0 < d) (hp : 0 ≤ p) (hr : p ≤ d) :
    Diffuse (n:=fun k => n k+2) (fun k => profile (e k) p) 0 := by
  obtain ⟨_,_,_,g⟩ := weak_gap e hn hd hp hr
  exact g.diffuse

theorem ordered_iff_le (hd : 0 < d) (hp : 0 ≤ p) (hr : p ≤ d)
    (hz : 0 ≤ Jz) (hJ : Jz < J) (hβ : 0 < β) :
    ordered (series hd p J Jz) β ↔ 4 < β*J := by
  obtain ⟨_,_,_,g⟩ := weak_gap (label hd) (extra_top hd) hd hp hr
  exact WeakGap.ordered_iff (f:=series hd p J Jz) (T:=fun k => profile (label hd k) p)
    g (J:=J) (Jz:=Jz) (fun _ => rfl) hβ hz hJ

theorem marginal_ordered_iff (hd : 0 < d) (hz : 0 ≤ Jz) (hJ : Jz < J) (hβ : 0 < β) :
    ordered (series hd d J Jz) β ↔ 4 < β*J :=
  ordered_iff_le hd (Nat.cast_nonneg d) le_rfl hz hJ hβ

theorem concentration (hd : 0 < d) (hp : 0 ≤ p) (hr : p ≤ d)
    (hz : 0 ≤ Jz) (hJ : Jz < J) (hβ : 0 < β) (hm : Phase (β*J/2) m) :
    let H := power hd p J Jz
    let N := fun k => extra d k+2
    Tendsto (fun k => ProductEnergy.logZ (H k) β/N k) atTop
      (𝓝 (Layer.Thermal.pressure (β*J/2) m)) ∧
    Tendsto (fun k => gibbs (H k) (H k) β/N k) atTop (𝓝 (-J*m^2/2)) ∧
    Tendsto (fun k => gibbs (H k) (planar (N k)) β/(N k:ℝ)^2) atTop (𝓝 (m^2)) ∧
    Tendsto (fun k => gibbs (H k) ((jz (N k))^2) β/(N k:ℝ)^2) atTop (𝓝 0) ∧
    Tendsto (fun k => gibbs (H k) ((radiusError (N k) m)^2) β/(N k:ℝ)^4) atTop (𝓝 0) ∧
    Tendsto (fun k => (mean (Mixed.state (N k) (2*m) 0) (H k) -
      gibbs (H k) (H k) β)/N k) atTop (𝓝 0) ∧
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ t : ℝ,
      let ρ := evolve (propagator (H k) t) (Mixed.state (N k) (2*m) 0)
      mean ρ ((radiusError (N k) m)^2)/(N k:ℝ)^4 < ε ∧
      mean ρ (((lossError (N k) m)^2)^2)/(N k:ℝ)^4 < ε := by
  obtain ⟨_,_,_,g⟩ := weak_gap (label hd) (extra_top hd) hd hp hr
  refine ⟨g.diffuse.pressure_limit hm hβ hz hJ.le,g.diffuse.energy hm hβ hz hJ.le,
    g.plane hm hβ hz hJ,g.diffuse.axial hm hβ hz hJ,?_,
    g.diffuse.product_match hm hβ hz hJ.le,fun _ he => g.quench_concentration hm hβ hz hJ he⟩
  have hh := (g.equilibrium hm Jz).radius_concentration g hm (by positivity)
    (by linarith only [mul_lt_mul_of_pos_left hJ hβ])
  exact hh.congr fun k => by rw [Velocity.Pointer.base_mean (ferro_symm _ _ _)]; rfl

theorem matched_concentration (hd : 0 < d) (hp : 0 ≤ p) (hr : p ≤ d)
    (hz : 0 ≤ Jz) (hJ : Jz < J) (hs : 0 < s) (hu : s < 1) :
    let H := power hd p J Jz
    let N := fun k => extra d k+2
    let γ := fun k => matchingBeta (profile (label hd k) p) J Jz s
    ordered (series hd p J Jz) (inverseTemp J s) ∧
    (∀ k, 0 < γ k ∧ ∀ b, (0 < b ∧ gibbs (H k) (H k) b =
      mean (Mixed.state (N k) s 0) (H k)) ↔ b = γ k) ∧
    Tendsto γ atTop (𝓝 (inverseTemp J s)) ∧
    Tendsto (fun k => gibbs (H k) ((radiusError (N k) (s/2))^2) (γ k)/(N k:ℝ)^4)
      atTop (𝓝 0) ∧
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ t : ℝ,
      let ρ := evolve (propagator (H k) t) (Mixed.state (N k) s 0)
      mean ρ ((radiusError (N k) (s/2))^2)/(N k:ℝ)^4 < ε ∧
      mean ρ (((lossError (N k) (s/2))^2)^2)/(N k:ℝ)^4 < ε := by
  obtain ⟨_,_,_,g⟩ := weak_gap (label hd) (extra_top hd) hd hp hr
  have h (k) : Regular (profile (label hd k) p) 0 := by
    rcases hr.eq_or_lt with h|h
    · subst p
      exact zero_regular (border_regular _ hd (side_two (label hd k)))
        (div_nonneg (by positivity) (by positivity))
    exact zero_regular (regular _ hd (side_two (label hd k)) hp h) (gap_pos hd h).le
  have hj := hz.trans_lt hJ
  have hm := inverseTemp_phase hj hs hu
  have hb := inverseTemp_pos hj hs hu
  have hu' : |s| ≤ 1 := by rw [abs_of_pos hs]; exact hu.le
  have he := g.matched hm hb.le (Jz:=Jz)
    (γ:=fun k => matchingBeta (profile (label hd k) p) J Jz s)
    (Eventually.of_forall fun k => by
      rw [show 2*(s/2)=s by ring]
      exact matchingBeta_energy (h k) (by omega) hj hJ hs.ne' hu')
  refine ⟨(ordered_iff_le hd hp hr hz hJ hb).mpr (inverseTemp_ordered hj hs hu),
    fun k => matchingBeta_spec (h k) (by omega) hj hJ hs.ne' hu',
    g.diffuse.matching_limit hs hu hz hJ (r:=fun _ => s)
      (by rw [abs_of_pos hs]; exact tendsto_const_nhds),?_,?_⟩
  · have hx := he.radius_concentration g hm (by positivity)
      (by linarith only [mul_lt_mul_of_pos_left hJ hb])
    exact hx.congr fun k => by rw [Velocity.Pointer.base_mean (ferro_symm _ _ _)]; rfl
  intro ε hε
  have hx := g.quench_concentration hm hb hz hJ hε
  rw [show 2*(s/2)=s by ring] at hx
  exact hx

end Squeezing.GraphEnergy.Torus
