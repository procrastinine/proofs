module

public import Quench.Three.Fusion.Plateau
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Convergence through the physical edges

The plateau values are nonzero. The identity BC = W and the shifted
product for W therefore fix B even at the edges where a one-sided
Julia estimate alone degenerates. The proof permits the observation
point to move with the system size.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Inversion Real

variable {ι : Type*} {β : Bulk ell} {l : Filter ι} {N : ι → ℕ}
  {L : ∀ i, Level (N i)} {Y : ι → ℝ} {c t : ℂ} {T : ι → ℂ}

theorem moving_constant {F : ι → ℂ → ℂ} {r : ℝ}
    (h : TendstoLocallyUniformlyOn F (fun _ => c) l (window r)) (ht : |t.re| < r)
    (hT : Tendsto T l (𝓝 t)) : Tendsto (fun i => F i (T i)) l (𝓝 c) :=
  h.tendsto_comp continuousWithinAt_const ht (by
    rw [(window_open r).nhdsWithin_eq ht]
    exact hT)

theorem Limits.W_moving [l.NeBot] (u : Limits β l L (fun _ => c) (fun _ => c))
    (h : Regime β l L Y) (ht : |t.re| < 1) (hT : Tendsto T l (𝓝 t)) :
    Tendsto (fun i => (L i).w (T i)) l (𝓝 c) := by
  have hx := abs_lt.mp ht
  have hm : |(t-1/2).re| < 3/2 := by simp [abs_lt]; constructor <;> linarith
  have hp : |(t+1/2).re| < 3/2 := by simp [abs_lt]; constructor <;> linarith
  have hz := u.z_locally h
  have h₁ := moving_constant hz hm (hT.sub_const (1/2))
  have h₂ := moving_constant hz hp (hT.add_const (1/2))
  have hh := (h₁.mul h₂).sub_const 1
  have he : c*c = 1+c := u.product 0 (by norm_num [window])
  rw [he, add_sub_cancel_left] at hh
  refine hh.congr' ?_
  filter_upwards [h.positive,
    hT.eventually ((window_open 1).mem_nhds (show t ∈ window 1 from ht))]
    with i hn hi
  have hi' : |(T i).re| < 1 := hi
  rw [(L i).second_strip hn (by linarith), add_sub_cancel_left]

theorem Limits.B_moving [l.NeBot] (u : Limits β l L (fun _ => c) (fun _ => c))
    (h : Regime β l L Y) (ht : t ∈ strip) (hT : Tendsto T l (𝓝[strip] t)) :
    Tendsto (fun i => (L i).B β (T i)) l (𝓝 1) := by
  have he : c*c = 1+c := u.product 0 (by norm_num [window])
  have hn : c ≠ 0 := by intro hc; simp [hc] at he
  have hx : |t.re| ≤ 1/2 := ht
  have hc := moving_constant (u.C_locally h) (t := t) (by linarith) (hT.mono_right nhdsWithin_le_nhds)
  have hw := u.W_moving h (by linarith : |t.re| < 1) (hT.mono_right nhdsWithin_le_nhds)
  have hb := hw.div hc hn
  rw [div_self hn] at hb
  refine hb.congr' ?_
  filter_upwards [hT.eventually self_mem_nhdsWithin,hc.eventually_ne hn] with i hi hne
  rw [Pi.div_apply, ← (L i).BC β hi, mul_div_cancel_right₀ _ hne]

theorem Regime.B_closed (h : Regime β l L Y) :
    TendstoLocallyUniformlyOn (fun i => (L i).B β) (fun _ => 1) l strip := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro t ht
  have ht' : Tendsto (fun x : ι × ℂ => (L x.1).B β x.2) (l ×ˢ 𝓝[strip] t) (𝓝 1) := by
    rw [tendsto_iff_ultrafilter]
    intro p hp
    have h' := h.comp (tendsto_fst.mono_left hp)
    obtain ⟨c,-,u⟩ := h'.ultralimit p le_rfl
    exact u.B_moving h' ht (tendsto_snd.mono_left hp)
  rw [nhds_eq_comap_uniformity,tendsto_comap_iff] at ht'
  exact ht'

theorem plateau {N : ℕ → ℕ} {L : ∀ i, Level (N i)}
    (Ω : ∀ i, Vacuum (finRotate (N i)) Colour)
    (hn : Tendsto N atTop atTop)
    {D : ℝ} (hD : ∀ᶠ i in atTop, (N i : ℝ)*((L i).energy - (Ω i).energy) ≤ D) :
    TendstoLocallyUniformlyOn (fun i => (L i).B β) (fun _ => 1) atTop strip ∧
    ∃ (s : ℕ → ℕ) (c : ℂ), StrictMono s ∧
      (c = (goldenRatio : ℂ) ∨ c = (goldenConj : ℂ)) ∧
      TendstoLocallyUniformlyOn (fun i => (L (s i)).C β) (fun _ => c) atTop (window 2) ∧
      TendstoLocallyUniformlyOn (fun i => (L (s i)).z) (fun _ => c) atTop (window (3/2)) := by
  obtain ⟨Y,h⟩ := Regime.of_energy (β := β) Ω hn hD
  exact ⟨h.B_closed,h.subsequence⟩

end Quench.Potts.Three.Spectral
end
