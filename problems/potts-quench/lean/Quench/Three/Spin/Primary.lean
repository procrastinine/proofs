module

public import Quench.Three.Spin.Control
public import Quench.Three.Contact.Profile
public import Quench.Potts.Rectangles.ThermalDistinct

/-!
# The amplitude is a single low-energy spin weight

The leading term in the long-time profile determines the squared
matrix element between the vacuum and the lowest charged window.
A finite-window bound then controls this amplitude uniformly over
all limiting tables with the same reference convention.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus Spectral RowSpectrum Modular

variable {f : Colour → ℝ} {γ ζ A u : ℝ} {w : Weights} {W : ℕ → Weights}

theorem first_magnetic_energy : energy ⟨2,0,0⟩ = 2/15 := by
  norm_num [energy_eq,number]

theorem above_magnetic {a : Label} (ho : a ≠ origin) (ha : a ≠ ⟨2,0,0⟩) :
    2/15 < energy a := by
  obtain ⟨i,m,k⟩ := a
  have hm := Nat.cast_nonneg (α := ℝ) m
  have hk := Nat.cast_nonneg (α := ℝ) k
  fin_cases i <;> norm_num [energy_eq,number,origin] at ho ha ⊢ <;> try linarith
  all_goals
    have hx : (1:ℝ) ≤ m+k := by exact_mod_cast (show 1 ≤ m+k by omega)
    linarith

theorem HasProfile.primary (hp : HasProfile w A) (h₀ : w (origin,origin) = 0) :
    w (origin,⟨2,0,0⟩) = A := by
  have hs : Summable (fun b => ‖exp (-energy b) • w (origin,b)‖) := by
    simpa only [timeTerm,smul_eq_mul,neg_one_mul,mul_comm]
      using (hp 1 one_pos).summable.norm
  have hl := first_term (e := energy) (u := fun b => w (origin,b))
    (⟨2,0,0⟩ : Label) (fun b hb hu => by
      rw [first_magnetic_energy]
      exact above_magnetic (fun he => hu (he ▸ h₀)) hb) hs
  have hx : Tendsto (fun s : ℝ => 1-exp (-s)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (show Tendsto (fun s : ℝ => exp (-s)) atTop (𝓝 0) from tendsto_exp_neg_atTop_nhds_zero)
  have hy := (hx.rpow_const (p := -(4/15:ℝ)) (.inl one_ne_zero)).const_mul A
  rw [one_rpow,mul_one] at hy
  refine tendsto_nhds_unique hl (hy.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with s hs'
  have he : (∑' b, exp (-s * energy b) • w (origin,b)) = A * axisProfile s := by
    simpa only [smul_eq_mul,timeTerm,mul_comm] using (hp s hs').tsum_eq
  rw [he,first_magnetic_energy,smul_eq_mul,profile_factor hs',
    show -(2/15)*s = -(s*(2/15)) by ring,exp_neg (s*(2/15))]
  field_simp

theorem Control.primary (h : Control W u) (hp : HasProfile (W 0) A) :
    W 0 (origin,⟨2,0,0⟩) = A :=
  hp.primary (h.neutral origin (.inl rfl))

theorem Reference.profile_bound (h : Reference f γ ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} {l : Filter ι} [l.NeBot]
      {N : ι → ℕ} [∀ i, NeZero (N i)]
      {S : ∀ i, RowSpectrum Colour (N i)} {w : Weights} {A : ℝ},
      Tendsto N l atTop → (∀ i, (S i).Orthonormal) →
      HasTable l S f (fun i => ceiling f γ (N i)) w → HasProfile w A → A ≤ C := by
  obtain ⟨T,hT,ht⟩ := ceiling_matrix h.record_exp h.decay_exp h.subcritical
    (r := 1) (B := 1) one_pos one_pos
  refine ⟨blockBound T (ζ+γ) 0 (2/15), by unfold blockBound; positivity,
    ?_⟩
  intro ι l _ N _ S w A hN ho hw hp
  have hb : Blocks l S f (fun i => ceiling f γ (N i)) T (ζ+γ) := by
    refine ⟨hT,h.positive,Eventually.of_forall fun i =>
      ceiling_pos h.centred h.unit γ (NeZero.pos _),?_⟩
    exact Eventually.of_forall fun i K H hK hH =>
      ht _ h.centred h.unit _ (NeZero.pos _) _ (by simp) (by simp) (S i) (ho i)
        K H 1 hK hH one_pos le_rfl
  rw [← hp.primary (hw.neutral hN h.centred origin origin (.inl rfl) (.inl rfl))]
  refine le_of_tendsto (hw _) ?_
  filter_upwards [hb.bounded (origin,⟨2,0,0⟩)] with i hi
  simpa only [energy_origin,first_magnetic_energy] using hi.2

end Quench.Potts.Three.Magnetic
