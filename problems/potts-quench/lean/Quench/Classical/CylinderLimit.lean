module

public import Quench.Classical.Cylinder

/-!
# The two-point function on the classical three-state cylinder

At any nonzero longitudinal separation the normalization is the
squared spin matrix element from the vacuum to the lightest charged
doublet. The ratio version refers only to bond probabilities and
allows both pairs of sites to vary with the lattice spacing.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus Spectral RowSpectrum Modular FK

local notation "γ₀" => (26/25:ℝ)
local notation "x₀" => (2/15:ℝ)

variable {ι : Type*} {l : Filter ι} {N t s : ι → ℕ} [∀ i, NeZero (N i)]
  {S : ∀ i, RowSpectrum Colour (N i)} {f : Colour → ℝ} {r θ : ℝ}

theorem wave_primary (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hn : Tendsto N l atTop) (ho : ∀ i, (S i).Orthonormal)
    (ht : Tendsto (fun i => (t i:ℝ)/N i) l (𝓝 (r/(2*π)))) (hr : 0 < r)
    (hs : Tendsto (fun i => (s i:ℝ)/N i) l (𝓝 (θ/(2*π)))) :
    Tendsto (fun i => vacuumWave (S i) f (t i) (s i) / (magneticMass (S i) f:ℂ)) l
      (𝓝 (↑(Thermal.cylinder x₀ r θ) : ℂ)) := by
  have h := spin_reference hf hv
  rw [tendsto_iff_ultrafilter]
  intro v hl
  have hn' := hn.mono_left hl
  have h₁ : ∀ᶠ i in v, (1:ℝ)*N i ≤ N i := .of_forall fun _ => by simp
  have h₂ : ∀ᶠ i in v, (N i:ℝ) ≤ 1*N i := .of_forall fun _ => by simp
  have ha := h.axisBound hn' one_pos one_pos h₁ h₂
  have hA : ∀ᶠ i in v, 0 < ceiling f γ₀ (N i) :=
    .of_forall fun i => ceiling_pos hf hv γ₀ (NeZero.pos _)
  obtain ⟨w,hw⟩ := h.compact one_pos one_pos hn' h₁ h₂ ho
  obtain ⟨W,rfl,hW⟩ := h.control one_pos one_pos hn' hn' h₁ h₂ ho hw
  have hm := hw.magnetic hf hv hn' ho
  have hx := hw.wave_limit hW (by norm_num) (by norm_num) hn' ho hA ha (ht.mono_left hl) hr
    (hs.mono_left hl)
  have he : (W 0 (origin,⟨2,0,0⟩):ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hy := hx.div ((Complex.continuous_ofReal.tendsto _).comp (hw (origin,⟨2,0,0⟩))) he
  rw [Complex.ofReal_mul,mul_div_cancel_left₀ _ he] at hy
  refine hy.congr fun i => ?_
  change vacuumWave (S i) f (t i) (s i) / (ceiling f γ₀ (N i):ℂ) /
    (↑(magneticMass (S i) f / ceiling f γ₀ (N i)):ℂ) = _
  rw [Complex.ofReal_div]
  exact div_div_div_cancel_right₀
    (by exact_mod_cast (ceiling_pos hf hv γ₀ (NeZero.pos (N i))).ne' :
      (ceiling f γ₀ (N i):ℂ) ≠ 0) _ _

theorem cylinder_primary (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hn : Tendsto N l atTop) (ho : ∀ i, (S i).Orthonormal)
    (ht : Tendsto (fun i => (t i:ℝ)/N i) l (𝓝 (r/(2*π)))) (hr : 0 < r)
    {p : ∀ i, Fin (N i)} (hp : Tendsto (fun i => ((p i).val:ℝ)/N i) l (𝓝 (θ/(2*π)))) :
    Tendsto (fun i => cylinderPoint (t i) (p i) / magneticMass (S i) f)
      l (𝓝 (Thermal.cylinder x₀ r θ)) := by
  have h := (Complex.continuous_re.tendsto _).comp
    (wave_primary hf hv hn ho ht hr (s := fun i => (p i).val) hp)
  refine h.congr' ?_
  filter_upwards [hn.eventually square_gap] with i hi
  rw [Function.comp_apply,← (hi _).cylinder_eq (ho i) hf hv,← Complex.ofReal_div,Complex.ofReal_re]

theorem contrast_exists : ∃ f : Colour → ℝ, ∑ i, f i = 0 ∧ spinVariance f = 1 := by
  let x := √((3:ℝ)/2)
  have hx : x*x = 3/2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨![x,-x,0],?_,?_⟩
  · simp [Fin.sum_univ_three]
  norm_num [spinVariance,q,Colour,Fin.sum_univ_three,hx]

theorem cylinder_exists :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (t : ℕ) (p : Fin n),
      Tendsto (torusPoint t p) atTop (𝓝 (cylinderPoint t p)) := by
  obtain ⟨f,hf,hv⟩ := contrast_exists
  filter_upwards [square_gap] with n hn
  intro _ t p
  obtain ⟨T,hT,_⟩ := exists_orthonormal Colour n 1
  have h := (hn T).cylinder_limit hT hf hv t p
  rw [← (hn T).cylinder_eq hT hf hv t p] at h
  exact (Complex.continuous_re.tendsto _).comp h

theorem cylinder_ratio (hn : Tendsto N l atTop)
    (ht : Tendsto (fun i => (t i:ℝ)/N i) l (𝓝 (r/(2*π)))) (hr : 0 < r)
    {p : ∀ i, Fin (N i)} (hp : Tendsto (fun i => ((p i).val:ℝ)/N i) l (𝓝 (θ/(2*π))))
    {r' θ' : ℝ} (hs : Tendsto (fun i => (s i:ℝ)/N i) l (𝓝 (r'/(2*π)))) (hr' : 0 < r')
    {u : ∀ i, Fin (N i)} (hu : Tendsto (fun i => ((u i).val:ℝ)/N i) l (𝓝 (θ'/(2*π)))) :
    Tendsto (fun i => cylinderPoint (t i) (p i) / cylinderPoint (s i) (u i)) l
      (𝓝 (Thermal.cylinder x₀ r θ / Thermal.cylinder x₀ r' θ')) := by
  obtain ⟨f,hf,hv⟩ := contrast_exists
  choose T hT _ using fun i => exists_orthonormal Colour (N i) 1
  have he : 0 < Thermal.cylinder x₀ r' θ' := Real.rpow_pos_of_pos (Thermal.cylinder_gap hr' _) _
  have ha := cylinder_primary hf hv hn hT ht hr hp
  have hb := cylinder_primary hf hv hn hT hs hr' hu
  refine (ha.div hb he.ne').congr' ?_
  filter_upwards [hb.eventually (lt_mem_nhds he)] with i hi
  exact div_div_div_cancel_right₀ (ne_of_apply_ne (fun x => cylinderPoint (s i) (u i) / x)
    (by simpa only [div_zero] using hi.ne')) _ _

end Quench.Potts.Three.Magnetic
