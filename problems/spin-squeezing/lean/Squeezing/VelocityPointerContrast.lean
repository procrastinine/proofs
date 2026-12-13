module

public import Squeezing.VelocityPointerRegression

@[expose] public section

/-!
# Contrast up to every early time

The mean spin stays macroscopic throughout any interval whose length
is little-oh of the square root of the volume. No frequency test or
choice of the final readout time is used in this estimate.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter MixedNoise
open scoped Topology

section Finite

variable {N : ℕ} {H σ : Op N}

theorem after_positive (h : 0 ≤ σ) (U : Op N) : 0 ≤ evolve U σ := by
  obtain ⟨V,he,_⟩ := prepared_factor h
  rw [evolve,he]
  simpa only [star_mul,mul_assoc] using! gram_nonneg (U*V)

theorem after_trace (ht : basisTrace σ = 1) {U : Op N} (hu : U ∈ unitary (Op N)) :
    basisTrace (evolve U σ) = 1 := by
  rw [evolve,cyclic,←mul_assoc,hu.1,one_mul,ht]

theorem after_mean (H σ A : Op N) (t : ℝ) :
    mean (evolve (propagator H t) σ) A = mean σ (translate H A t) := by
  rw [mean,mean,evolve,translate]
  simp only [mul_assoc]
  rw [cyclic]
  simp only [mul_assoc]

theorem after_rms (h : H.toLinearMap.IsSymmetric) (σ A : Op N) (t : ℝ) :
    Ward.prepared (evolve (propagator H t) σ) A = Ward.prepared σ (translate H A t) := by
  rw [Ward.prepared,Ward.prepared,after_mean,translate_mul h,translate_star]

end Finite

variable {β χ m : ℝ} {s : Spin.System β χ m} {t u : ℕ → ℝ}

def output (s : Spin.System β χ m) (n : ℕ) (t : ℝ) :=
  evolve (propagator (s.f.H n) t) (oriented s n)

theorem output_positive (s : Spin.System β χ m) (n : ℕ) (t : ℝ) : 0 ≤ output s n t :=
  after_positive (oriented_positive s n) _

theorem output_trace (s : Spin.System β χ m) (n : ℕ) (t : ℝ) :
    basisTrace (output s n t) = 1 :=
  after_trace (oriented_trace s n) (propagator_unitary (s.f.hermitian n) _)

theorem motion_thermal (h : s.Order)
    (he : Tendsto (fun n => t n / Real.sqrt (s.f.sites n)) atTop (𝓝 0)) :
    Tendsto (fun n => thermal (s.f.H n)
      (translate (s.f.H n) (Spin.plane (s.f.sites n) m) (t n) -
       Spin.plane (s.f.sites n) m) β) atTop (𝓝 0) := by
  obtain ⟨k,K,_,hb⟩ := h.bounded
  have hh := he.abs.const_mul (speedCost (k+1) K (2*m⁻¹) β)
  rw [abs_zero,mul_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => thermal_nonneg) ?_ hh
  filter_upwards [hb] with n en
  obtain ⟨a,b⟩ := Spin.plane_local (s.sites n) s.signal
  rw [←Real.sq_sqrt (s.volume n).le] at a b
  have hp := Real.sqrt_pos.mpr (s.volume n)
  have hv := motion (s.f.hermitian n) (en.grow (l:=k+1) (by omega) le_rfl le_rfl)
    (a.larger (by omega) le_rfl (sq_pos_of_pos hp)) (b.larger (by omega) le_rfl (sq_pos_of_pos hp))
    hp s.temp 0 (t n)
  rw [translate_zero,sub_zero,mul_div_assoc,←abs_of_pos hp,←abs_div] at hv
  exact hv

theorem motion_measured (h : s.Order)
    (he : Tendsto (fun n => t n / Real.sqrt (s.f.sites n)) atTop (𝓝 0)) :
    Tendsto (fun n => Ward.prepared (oriented s n)
      (translate (s.f.H n) (Spin.plane (s.f.sites n) m) (t n) -
       Spin.plane (s.f.sites n) m)) atTop (𝓝 0) := by
  obtain ⟨M,hw⟩ := oriented_work h
  refine direct_limit s.f.hermitian (fun n => (s.transverse n).hQ) s.temp.le
    (Eventually.of_forall (oriented_fixed s)) hw
    (fun n => ((raw_charge s n).translate (s.f.hermitian n) (s.axial n) (t n)).sub
      (raw_charge s n)) (C:=m⁻¹+m⁻¹) ?_ (motion_thermal h he)
  refine Eventually.of_forall fun n => Multiplier.bounded (s.f.hermitian n) ?_
  have hm := Spin.norm_plane (s.sites n) s.signal
  exact (norm_sub_le _ _).trans (add_le_add ((translate_norm (s.f.hermitian n)).trans hm) hm)

theorem contrast (h : s.Order)
    (he : Tendsto (fun n => t n / Real.sqrt (s.f.sites n)) atTop (𝓝 0)) :
    Tendsto (fun n => mean (output s n (t n)) (jx (s.f.sites n))/(s.f.sites n:ℝ))
      atTop (𝓝 m) := by
  have hs := add_limit (Eventually.of_forall (oriented_positive s)) (motion_measured h he)
    (oriented_center h)
  simp only [sub_add_sub_cancel] at hs
  have ht := hs.const_mul m
  rw [mul_zero] at ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ht
  have hp := oriented_positive s n
  have htr := oriented_trace s n
  rw [Real.dist_eq,output,after_mean,Spin.mean_plane hp s.signal,←mul_sub_one,abs_mul,
    abs_of_pos s.signal]
  apply mul_le_mul_of_nonneg_left _ s.signal.le
  rw [←mean_one htr]
  exact prepared_change hp htr

theorem contrast_uniform (h : s.Order)
    (he : Tendsto (fun n => t n / Real.sqrt (s.f.sites n)) atTop (𝓝 0))
    (a : ℝ) (ha : 0 < a) :
    ∀ᶠ n in atTop, ∀ x : ℝ, |x| ≤ |t n| →
      |mean (output s n x) (jx (s.f.sites n))/(s.f.sites n:ℝ)-m| < a := by
  classical
  let test (n : ℕ) (x : ℝ) := |x| ≤ |t n| ∧
    ¬ |mean (output s n x) (jx (s.f.sites n))/(s.f.sites n:ℝ)-m| < a
  let v (n : ℕ) := if z : ∃ x, test n x then z.choose else 0
  have hv (n) : |v n| ≤ |t n| := by
    unfold v
    split
    next h => exact h.choose_spec.1
    next => rw [abs_zero]; exact abs_nonneg _
  have hn : Tendsto (fun n => v n / Real.sqrt (s.f.sites n)) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq,sub_zero]
    have hh := he.abs
    rw [abs_zero] at hh
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) hh
    rw [abs_div,abs_div]
    exact div_le_div_of_nonneg_right (hv n) (abs_nonneg _)
  filter_upwards [(Metric.tendsto_nhds.mp (contrast h hn)) a ha] with n hn
  rw [Real.dist_eq] at hn
  intro x hx
  by_contra hbad
  have hz : ∃ x, test n x := ⟨x,hx,hbad⟩
  unfold v at hn
  rw [dite_eq_left hz] at hn
  exact hz.choose_spec.2 hn

theorem output_regression (h : s.Order) (hu : Window s.spacing u)
    (hp : Tendsto (fun n => s.experiments.response n (u n)) atTop (𝓝 1)) :
    Tendsto (fun n => Ward.prepared (output s n (duration s u n))
      ((s.spacing.step n:ℂ) • trial (s.f.sites n) (slope s u n))) atTop (𝓝 0) := by
  refine (observed_regression h hu hp).congr fun n => ?_
  rw [output,after_rms (s.f.hermitian n),translate_smul]

end Squeezing.Velocity.Pointer
