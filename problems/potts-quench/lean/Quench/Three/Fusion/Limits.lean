module

public import Quench.Three.Fusion.Normal
public import Quench.Three.Fusion.Seam

/-!
# Classification of all limits in the low-energy regime

The shift identity and the small tangent factor give the matching
relations directly in the limit. Boundedness and holomorphy imply
constancy. The shifted product of C then gives its quadratic equation.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Inversion Set

variable {ι : Type*} {β : Bulk ell} {l : Filter ι} {N : ι → ℕ}
  {L : ∀ i, Level (N i)} {Y : ι → ℝ} {C Z : ℂ → ℂ}

structure Limits (β : Bulk ell) (l : Filter ι) {N : ι → ℕ}
    (L : ∀ i, Level (N i)) (C Z : ℂ → ℂ) : Prop where
  crossed : ∀ t ∈ window 2, Tendsto (fun i => (L i).C β t) l (𝓝 (C t))
  shifted : ∀ t ∈ window (3/2), Tendsto (fun i => (L i).z t) l (𝓝 (Z t))

namespace Limits

variable [l.NeBot] (u : Limits β l L C Z) (h : Regime β l L Y)

include u

theorem reflect_C (t : ℂ) (ht : t ∈ window 2) : C (-star t) = star (C t) := by
  refine tendsto_nhds_unique (u.crossed _ (by simpa [window] using ht))
    ((u.crossed t ht).star.congr ?_)
  exact fun i => ((L i).C_mirror β t).symm

theorem reflect_Z (t : ℂ) (ht : t ∈ window (3/2)) : Z (-star t) = star (Z t) := by
  refine tendsto_nhds_unique (u.shifted _ (by simpa [window] using ht))
    ((u.shifted t ht).star.congr ?_)
  exact fun i => ((L i).z_reflect t).symm

theorem product (t : ℂ) (ht : t ∈ window (3/2)) :
    C (t-1/2) * C (t+1/2) = 1 + Z t := by
  have hx := abs_lt.mp (show |t.re| < 3/2 from ht)
  have hm : t-1/2 ∈ window 2 := by simp [window,abs_lt]; constructor <;> linarith
  have hp : t+1/2 ∈ window 2 := by simp [window,abs_lt]; constructor <;> linarith
  exact tendsto_nhds_unique (((u.crossed _ hm).mul (u.crossed _ hp)).congr fun i =>
    (L i).C_shift β (t := t) (by rw [abs_lt]; constructor <;> linarith))
    ((u.shifted _ ht).const_add 1)

include h

theorem match_left (t : ℂ) (ht : t.re = -3/4) : Z t = C (t+5/2) := by
  have hs : |(t+1).re| < 1/2 := by norm_num [ht]
  have hb := B_one h.large h.deficit_zero (t := t+1/2) (by norm_num [ht])
  have hc := u.crossed (t+5/2) (by norm_num [window,ht])
  have hz := u.shifted t (by norm_num [window,ht])
  have hu := scale_vanish hs h.large
  have he : C (t+5/2) = Z t := by
    have h₁ := hb.mul hc
    have h₂ := hz.add hu
    rw [one_mul] at h₁
    rw [add_zero] at h₂
    refine tendsto_nhds_unique (h₁.congr' ?_) h₂
    filter_upwards [h.positive] with i hn
    have ha := (L i).affine β hn (t := t+1) (by norm_num [ht]) (by norm_num [ht])
    rw [show t+1-1/2 = t+1/2 by ring, show t+1+3/2 = t+5/2 by ring,
      add_sub_cancel_right] at ha
    exact ha
  exact he.symm

theorem match_right (t : ℂ) (ht : t.re = 3/4) : Z t = C (t-5/2) := by
  have hs := u.match_left h (-star t) (by norm_num [ht])
  have he : -star t + 5/2 = -star (t-5/2) := by
    rw [star_sub, star_div₀, star_ofNat, star_ofNat]
    ring
  rw [he, u.reflect_Z t (by norm_num [window,ht]),
    u.reflect_C _ (by norm_num [window,ht])] at hs
  exact star_injective hs

theorem C_locally : TendstoLocallyUniformlyOn (fun i => (L i).C β) C l (window 2) :=
  h.C_normal.uniformOn (window_open _) (.of_forall C_diff_window) u.crossed

theorem z_locally : TendstoLocallyUniformlyOn (fun i => (L i).z) Z l (window (3/2)) :=
  h.z_normal.uniformOn (window_open _) (.of_forall z_diff_window) u.shifted

theorem constant :
    ∃ c : ℂ, c^2 = 1+c ∧ EqOn C (fun _ => c) (window 2) ∧
      EqOn Z (fun _ => c) (window (3/2)) := by
  have hc := ((u.C_locally h).differentiableOn (.of_forall C_diff_window) (window_open _)
    ).analyticOnNhd (window_open _)
  have hz := ((u.z_locally h).differentiableOn (.of_forall z_diff_window) (window_open _)
    ).analyticOnNhd (window_open _)
  have bc (t : ℂ) (ht : t ∈ window 2) : ‖C t‖ ≤ 7 := by
    refine le_of_tendsto (u.crossed _ ht).norm ?_
    filter_upwards [h.C_truncated |t.im| (by norm_num : (6:ℝ)<7)] with i hi
    exact hi t (le_of_lt ht) le_rfl
  have bz (t : ℂ) (ht : t ∈ window (3/2)) : ‖Z t‖ ≤ 50 := by
    refine le_of_tendsto (u.shifted _ ht).norm ?_
    filter_upwards [h.z_truncated |t.im|] with i hi
    exact hi t ht le_rfl
  obtain ⟨c,hc',hz'⟩ := joined_constant hz hc bz bc (u.match_left h) (u.match_right h)
  refine ⟨c,?_,hc',hz'⟩
  have he := u.product 0 (by norm_num [window])
  rw [hc' (show (0:ℂ)-1/2 ∈ window 2 by norm_num [window]),
    hc' (show (0:ℂ)+1/2 ∈ window 2 by norm_num [window]),
    hz' (show (0:ℂ) ∈ window (3/2) by norm_num [window])] at he
  rw [sq]
  exact he

end Limits

end Quench.Potts.Three.Spectral
end
