module

public import Squeezing.SpectrumLocalSpin

@[expose] public section

/-!
# The spectral criterion for bounded-strength quantum spin systems
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

open ChainOperators GuardHilbert Conjecture HybridGibbs Ward
open scoped InnerProductSpace
variable {β χ m : ℝ}
namespace Spin

/-- The origin of the axial field is chosen so that β⟨Q²⟩/N tends to χ.
Without spin reflection this condition refers to the raw second moment. -/
structure System (β χ m : ℝ) where
  f : Family
  sites : ∀ n, 0 < f.sites n
  axial : chargeInvariant f
  temp : 0 < β
  suscept : 0 < χ
  signal : 0 < m

namespace System

variable (s : System β χ m)

theorem volume (n : ℕ) : 0 < (s.f.sites n:ℝ) := by exact_mod_cast s.sites n

def spacing : Scale where
  step n := (Real.sqrt (s.f.sites n))⁻¹
  pos n := by have := s.volume n; positivity
  small := tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp s.f.growing))

theorem spacing_sq (n : ℕ) : s.spacing.step n^2 = 1/(s.f.sites n:ℝ) := by
  change (Real.sqrt (s.f.sites n))⁻¹^2 = _
  rw [inv_pow,Real.sq_sqrt (s.volume n).le,one_div]

def transverse (n : ℕ) :=
  raw (s.f.H n) (s.f.hermitian n) (s.axial n) m

def experiments : Sample s.spacing β (β/χ) where
  size := s.f.sites
  m n := (s.transverse n).corrected
  temp := s.temp
  ratio := div_pos s.temp s.suscept

structure Order (s : System β χ m) : Prop where
  bounded : ∃ k : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
    Expansion (s.f.H n) k K (K*s.f.sites n)
  radius : Tendsto (fun n => (s.transverse n).radial β) atTop (𝓝 0)
  axial : Tendsto (fun n => β*gibbs (s.f.H n) (jz (s.f.sites n)^2) β /
    (s.f.sites n:ℝ)) atTop (𝓝 χ)

theorem bound (n : ℕ) : ‖(s.transverse n).A‖^2 ≤ 1+m⁻¹^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_plane (s.sites n) s.signal) 2).trans
    (le_add_of_nonneg_left zero_le_one)

theorem invariant_limit : Tendsto (fun n =>
    ‖star (s.experiments.m n).A*(s.experiments.m n).A -
      (s.experiments.m n).A*star (s.experiments.m n).A‖ / s.spacing.step n)
    atTop (𝓝 0) := by
  let c := Radius.coeff (1+m⁻¹^2)
  have hc : 0 < c := Radius.coeff_pos (by positivity)
  have ht : Tendsto (fun n => c*m⁻¹^2*s.spacing.step n) atTop (𝓝 0) := by
    simpa only [mul_zero] using s.spacing.small.const_mul (c*m⁻¹^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => div_nonneg (norm_nonneg _) (s.spacing.pos n).le) (fun n => ?_)
  rw [div_le_iff₀ (s.spacing.pos n),mul_assoc,←sq,s.spacing_sq]
  apply ((s.transverse n).comm_bound (s.bound n)).trans
  exact (mul_le_mul_of_nonneg_left (small (s.sites n) s.signal) hc.le).trans_eq (by ring)

theorem speed_bound (h : s.Order) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
    (s.experiments.m n).gapMoment β ≤ C*s.spacing.step n^2 := by
  obtain ⟨k,K,hK,hl⟩ := h.bounded
  have hm := s.signal
  have hc : 0 ≤ correctedBudget m⁻¹ := by unfold correctedBudget; positivity
  have hb := Magnet.speedLimit_nonneg (k+3) hK hc s.temp
  refine ⟨Magnet.speedLimit (k+3) K (correctedBudget m⁻¹) β+1,by positivity,?_⟩
  filter_upwards [hl] with n hn
  obtain ⟨a,b⟩ := corrected_local (s.sites n) s.signal
  have ha := a.larger (l:=k+3) (by omega) le_rfl (s.volume n)
  have hb' := b.larger (l:=k+3) (by omega) le_rfl (s.volume n)
  apply ((s.experiments.m n).local_speed ha hb' (hn.grow (by omega) le_rfl le_rfl) s.temp).trans
  rw [s.spacing_sq,mul_one_div]
  exact div_le_div_of_nonneg_right (by linarith) (s.volume n).le

/-- The operator bounds follow from locality, radius concentration
and susceptibility. No time-dependent estimate is assumed. -/
theorem static (h : s.Order) : Static s.experiments := by
  refine ⟨?_,s.invariant_limit,?_,s.speed_bound h⟩
  · have ht := h.radius.const_mul (Radius.coeff (1+m⁻¹^2)^2)
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => rad_nonneg _ _) (fun n =>
        (s.transverse n).radial_bound β (by nlinarith [sq_nonneg m⁻¹]) (s.bound n))
  have hv := h.axial.div_const χ
  rw [div_self s.suscept.ne'] at hv
  apply hv.congr
  intro n
  rw [s.spacing_sq]
  change _ = β/χ*(1/(s.f.sites n:ℝ)*gibbs (s.f.H n) (jz (s.f.sites n)^2) β)
  exact (show ∀ b g n x : ℝ, b*g/n/x = b/x*(1/n*g) from by intros; ring) _ _ _ _

end System

end Spin

end Squeezing.RotationSpectrum
