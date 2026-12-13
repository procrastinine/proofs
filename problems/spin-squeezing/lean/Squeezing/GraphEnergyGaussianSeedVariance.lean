module

public import Squeezing.GraphEnergyGaussianSeedSystem
public import Squeezing.VelocityPointerFloor

@[expose] public section

/-!
# Initial noise and conserved axial second moment

The axial second moment is fixed by the thermal susceptibility and is
unchanged at every time. A phase reference has a transverse moment of
the same order or smaller. Together these facts bound all transverse
variances above and below by positive multiples of volume at preparation.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter MixedNoise
open scoped Topology

variable {β χ m : ℝ} {s : Spin.System β χ m} {σ : ∀ n, Op (s.f.sites n)} {t u : ℕ → ℝ}


theorem Twirl.axial_rms (w : Twirl s σ) (h : s.Order) :
    Tendsto (fun n => Ward.prepared (σ n) (jz (s.f.sites n)) / Real.sqrt (s.f.sites n))
      atTop (𝓝 (Real.sqrt (χ/β))) := by
  refine (h.axial.div_const β).sqrt.congr fun n => ?_
  have he : star (jz (s.f.sites n)) = jz (s.f.sites n) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (s.transverse n).hQ
  rw [Ward.prepared,he,←sq,w.invariant n _ ((Commute.refl _).pow_right _),
    div_right_comm,mul_div_cancel_left₀ _ s.temp.ne',
    Real.sqrt_div' _ (s.volume n).le]

def Unsqueezed (s : Spin.System β χ m) (σ : ∀ n, Op (s.f.sites n)) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop,
    (∀ q, Witness (σ n) q → c ≤ q) ∧
    ∀ u v w : ℝ, u^2+v^2+w^2=1 →
      u*mean (σ n) (jx (s.f.sites n)) + v*mean (σ n) (jy (s.f.sites n)) +
        w*mean (σ n) (jz (s.f.sites n)) = 0 →
      c*(s.f.sites n) ≤ noise (σ n) (FieldRotation.spin u v w) ∧
        noise (σ n) (FieldRotation.spin u v w) ≤ C*(s.f.sites n)

theorem Reference.unsqueezed (w : Reference s σ) (h : s.Order) : Unsqueezed s σ := by
  obtain ⟨D,hy⟩ := w.transverse
  let K := |D|+(Real.sqrt (χ/β)+1)
  have hk : 0 < K := by unfold K; positivity
  have hm := half_pos s.signal
  refine ⟨floorRate (m/2) K,upperRate (m/2) K,by unfold floorRate; positivity,
    by unfold upperRate; positivity,?_⟩
  have ht := (w.center_iff h).mp w.center
  filter_upwards [hy,ht.eventually_const_lt (half_lt_self s.signal),
    (w.axial_rms h).eventually_lt_const (lt_add_one _)] with n hn hs hz
  have hp := Real.sqrt_pos.mpr (s.volume n)
  have ha := ((lt_div_iff₀ (s.volume n)).mp hs).le
  have hb := add_le_add (hn.trans (mul_le_mul_of_nonneg_right (le_abs_self D) hp.le))
    ((div_lt_iff₀ hp).mp hz).le
  rw [←add_mul] at hb
  exact ⟨fun _ => witness_floor (s.sites n) (w.pos n) (w.trace n) hm ha hk hb,
    fun _ _ _ => transverse_bounds (s.sites n) (w.pos n) (w.trace n) hm ha hk hb⟩


end Squeezing.Velocity.Pointer.Seed
