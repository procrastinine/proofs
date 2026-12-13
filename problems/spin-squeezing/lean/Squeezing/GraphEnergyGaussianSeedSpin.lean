module

public import Squeezing.GraphEnergyGaussianSeedAngle
public import Squeezing.VelocityPointerOrientation

@[expose] public section

/-!
# Orienting the physical spin at extensive transverse variance

The meters resolve the two components divided by volume with error of
order the inverse square root of volume. For a Hamiltonian with bounded
interaction strength per site, moving through the Gibbs square root costs
the same order by the thermal double commutator inequality.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum
variable {N k : ℕ} {H S A : Op N} {m K β : ℝ}


def spinSample (H : Op N) (hn : 0 < N) (β : ℝ) :=
  sample H (jz N) (meterX hn) (meterY hn) (width (Real.sqrt N)) β

theorem spin_positive (H : Op N) (hn : 0 < N) (β : ℝ) : 0 ≤ spinSample H hn β :=
  positive _ _ _ _

theorem spin_trace (h : H.toLinearMap.IsSymmetric) (hn : 0 < N) (β : ℝ) :
    basisTrace (spinSample H hn β) = 1 :=
  normalized h (Axial.spin_ladder N).symmetric (complete _ _ _) _ _

theorem spin_twirl (h : H.toLinearMap.IsSymmetric) (hn : 0 < N) (β : ℝ)
    (ha : Commute (jz N) A) :
    basisTrace (spinSample H hn β * A) = basisTrace (base H β * A) :=
  dual (Axial.spin_ladder N).symmetric (root_star h) (complete _ _ _) _ ha

theorem spin_fixed (h : H.toLinearMap.IsSymmetric) (hn : 0 < N) (β : ℝ)
    (ha : Commute (jz N) A) :
    mean (spinSample H hn β) A = gibbs H A β :=
  fixed h (Axial.spin_ladder N).symmetric (complete _ _ _) _ _ ha

def price (k : ℕ) (K β : ℝ) :=
  Real.sqrt (12 * (432 + rootCost (k+1) K 1 β ^ 2))

theorem phase_error (h : H.toLinearMap.IsSymmetric) (hn : 0 < N)
    (e : Expansion H k K (K*N)) (hβ : 0 < β) (hm : 0 < m)
    (hw : Absolute (Spin.plane N m) S) :
    let B := Spin.plane N m
    let σ := spinSample H hn β
    Ward.prepared σ (B - star B) ≤ (price k K β / m) / Real.sqrt N ∧
    Ward.prepared σ (B - S) ≤ (price k K β / m) / Real.sqrt N := by
  have hN := volume_pos hn
  have hr := Real.sqrt_pos.mpr hN
  let X := spinX N + Complex.I • spinY N
  have hd : hs (comm X (gibbsRoot H β)) ≤ rootCost (k+1) K 1 β / Real.sqrt N := by
    obtain ⟨a,b⟩ := Spin.plane_local hn zero_lt_one
    rw [inv_one,←Real.sq_sqrt hN.le] at a b
    have hh := root_rate (a.larger (l:=k+1) (by omega) le_rfl (sq_pos_of_pos hr))
      (b.larger (l:=k+1) (by omega) le_rfl (sq_pos_of_pos hr)) h
      (e.grow (by omega) le_rfl le_rfl) hβ.le hr (t:=0)
    rw [translate_zero,←pair_plane] at hh
    exact hh
  let E := loss (spinX N) (spinY N) (width (Real.sqrt N)) + hs (comm X (gibbsRoot H β))^2
  have he : E ≤ (432 + rootCost (k+1) K 1 β ^ 2) / Real.sqrt N ^ 2 := by
    have hb := add_le_add (spin_loss hn) (pow_le_pow_left₀ hs_nonneg hd 2)
    rw [div_pow,←add_div] at hb
    exact hb
  have bound (A : Op N) (ha : Ward.prepared (spinSample H hn β) ((m:ℂ) • A)^2 ≤ 12*E) :
      Ward.prepared (spinSample H hn β) A ≤ (price k K β / m) / Real.sqrt N := by
    rw [prepared_smul (spin_positive _ _ _),Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm] at ha
    rw [div_right_comm,le_div_iff₀' hm,le_div_iff₀ hr]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    exact (le_div_iff₀ (sq_pos_of_pos hr)).mp (ha.trans
      ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 12)).trans_eq (mul_div_assoc ..).symm))
  have hs := scale_absolute hw hm
  rw [←pair_scale N hm] at hs
  obtain ⟨hu,hv⟩ := accuracy h (Axial.spin_ladder N).symmetric (meterX hn) (meterY hn)
    (spin_charge N) (spinX_star N) (spinY_star N) hs (width (Real.sqrt N)) β
  refine ⟨bound _ ?_,bound _ ?_⟩
  · rw [scalar_sub,show (m:ℂ) • star (Spin.plane N m) = star X by
      unfold X
      rw [pair_scale N hm,star_const,Complex.star_def,Complex.conj_ofReal],←pair_scale N hm]
    exact hu.trans (mul_le_mul_of_nonneg_right (by norm_num)
      (add_nonneg (loss_nonneg _ _ _) (sq_nonneg _)))
  rw [scalar_sub,←pair_scale N hm]
  exact hv


end Squeezing.Velocity.Pointer.Seed
