module

public import Quench.Three.Characters.TorusShape
public import Quench.Three.Characters.MomentDerivative

/-!
# Locally uniform convergence with all mixed derivatives

The sequential formulation allows arbitrary moving real twists and
positive limiting aspects. The formula applies to any combination of
families that can be selected in the joint basis at finite size.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Modular

open Spectral
open scoped Classical Real

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {n : ℕ}
    {S : ∀ i, RowSpectrum Colour (N i)}

open FourPhase

variable {u y : ℝ} {U Y : ι → ℝ}

theorem mixed_congr {F G : ℝ → ℝ → ℂ} (h : ∀ u : ℝ, ∀ y : ℝ, 0 < y → F u y = G u y)
    (k m : ℕ) (u : ℝ) (hy : 0 < y) : mixed k m F u y = mixed k m G u y := by
  refine Filter.EventuallyEq.iteratedDeriv_eq k (.of_forall fun v => ?_)
  exact Filter.EventuallyEq.iteratedDeriv_eq m
    ((lt_mem_nhds hy : ∀ᶠ v : ℝ in 𝓝 y, 0 < v).mono fun t ht => h v t ht)

theorem Resolved.characters [l.NeBot]
    {c : ∀ i, (Fin (N i) → Colour) → ℂ} (d : Index → ℂ)
    (h : Resolved (l := l) S c (fun a => d a.family)) (hn : Tendsto N l atTop)
    (hu : Tendsto U l (𝓝 u)) (hy : Tendsto Y l (𝓝 y)) (hp : 0 < y) (k m : ℕ) :
    Tendsto (fun i => mixed k m (ringMoment (S i) (c i) 0 0) (U i) (Y i)) l
      (𝓝 (mixed k m (characterSum d) u y)) := by
  rw [← mixed_congr (fun u _ hy => physical_series d u hy) k m u hp]
  exact h.mixed_limit hn hu hy hp k m

def ringFunction (S : RowSpectrum Colour n) (u y : ℝ) : ℂ :=
  ∑ j, Complex.exp (-(y:ℂ)*S.scaled normalization j +
    Complex.I * u * ((n:ℝ)*(S.line j).momentum:ℝ))

theorem all_function (S : RowSpectrum Colour n) :
    ringFunction S = ringMoment S (fun _ => 1) 0 0 := by
  funext v t
  simp [ringFunction,ringMoment,modeMoment]

theorem characters [l.NeBot] (S : ∀ i, RowSpectrum Colour (N i)) (hn : Tendsto N l atTop)
    (hu : Tendsto U l (𝓝 u)) (hy : Tendsto Y l (𝓝 y)) (hp : 0 < y) (k m : ℕ) :
    Tendsto (fun i => mixed k m (ringFunction (S i)) (U i) (Y i)) l
      (𝓝 (mixed k m (characterSum (fun _ => 1)) u y)) := by
  simp only [all_function]
  exact Resolved.characters (fun _ => 1) (resolved_all l S) hn hu hy hp k m

theorem character_limit [l.NeBot] (S : ∀ i, RowSpectrum Colour (N i)) (hn : Tendsto N l atTop)
    (hu : Tendsto U l (𝓝 u)) (hy : Tendsto Y l (𝓝 y)) (hp : 0 < y) :
    Tendsto (fun i => ringFunction (S i) (U i) (Y i)) l
      (𝓝 (characterSum (fun _ => 1) u y)) := by
  simpa only [mixed,iteratedDeriv_zero] using characters S hn hu hy hp 0 0

end Quench.Potts.Three.Modular
end
