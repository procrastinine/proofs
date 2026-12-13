module

public import Squeezing.GraphSpinAngleDifference
public import Squeezing.GraphSpinSparseGamma

@[expose] public section

/-!
# The odd transition is controlled by the sparse highest-weight current
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
variable {S q a b : ℝ} {d i j k l N : ℕ}

open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture
  GraphEnergy GraphEnergy.Sharp SpinTraces OAT Mixed
open Complex (I)
open scoped InnerProductSpace
variable {H T L R : Op N} {A B : Single} {W : Mat N}

open ProductEnergy (raising)
open GibbsSymmetry
open GraphEnergy.Gaussian.Balance (site_next site_injective)
open GraphEnergy.Gaussian.Balance.Packet (C C_star C_idem C_charge P_star P_C D edge Ladders)
local notation "chargeAt" => GraphEnergy.Gaussian.Balance.site
variable (s : Ladders N)

theorem map_norm (j l : ℕ) : ‖mapTo s j l‖ ≤ 1 := by
  have h : ‖P N l‖ ≤ 1 := (P N l).opNorm_le_bound zero_le_one fun x =>
    (P_norm N l x).trans_eq (one_mul _).symm
  exact (norm_mul_le _ _).trans ((mul_le_mul (s.U_norm j) h (norm_nonneg _)
    zero_le_one).trans_eq (one_mul _))

theorem peak_input (hn : 0 < N) (hl : l ≤ N) (v : Space N) :
    jz N (mapTo s (N-l) l v) = (spin N l:ℂ) • mapTo s (N-l) l v ∧
      raising N (mapTo s (N-l) l v) = 0 := by
  have he := raise_map s hn (N-l) hl
  have hu := charge_map s (N-l) l
  rw [top_coord hl] at he hu
  constructor
  · exact congrArg (fun A : Op N => A v) hu
  change (raising N * mapTo s (N-l) l) v = _
  rw [he,smul_apply]
  simp [step]

theorem peak_record (T : Op N) (hn : 0 < N) (hk : k+1=l) (hl : l ≤ N) :
    star (mapTo s (N-l+1) k) * ad (raising N) T * mapTo s (N-l) l =
      (step (spin N l+1) (spin N l):ℂ) • record s T (N-l) k l := by
  have hx := left_multiply (lower_map s hn (N-l) (by omega : k ≤ N))
  rw [increment hk,top_coord hl,Nat.cast_one] at hx
  have hz : raising N * mapTo s (N-l) l = 0 :=
    ContinuousLinearMap.ext fun v => (peak_input s hn hl v).2
  rw [ad_eq,mul_sub,sub_mul,←mul_assoc _ (raising N),hx,scalar_mul,scalar_mul,
    ←mul_assoc _ T (raising N),mul_assoc _ (raising N),hz,mul_zero,sub_zero,record]

theorem peak_current {r : ℝ} (hn : 0 < N) (hk : k+1=l) (hl : l ≤ N)
    (hs : W.IsSymm) (hc : ∀ i, ∑ j, W i j=0) (hr : 1 ≤ r) :
    step (spin N l+1) (spin N l) * ‖record s (quad W) (N-l) k l‖ ≤
      6*Sparse.gamma W r*(1+(l:ℝ)/r)^2 := by
  let B := ad (raising N) (component Z W)
  have he := peak_record s (quad W) hn hk hl
  have ha := Sparse.gamma_nonneg W r
  have ht : ‖B*mapTo s (N-l) l‖ ≤ 2*Sparse.gamma W r*(1+(l:ℝ)/r)^2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    obtain ⟨hu,hv⟩ := peak_input s hn hl v
    refine (Sparse.highest_quadratic W hs hc hr l hu hv).trans ?_
    exact mul_le_mul_of_nonneg_left (((mapTo s (N-l) l).le_opNorm v).trans
      (mul_le_of_le_one_left (norm_nonneg _) (map_norm s _ _))) (by positivity)
  rw [raise_quad,mul_scalar,scalar_mul] at he
  have hg := congrArg norm he.symm
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat,
    abs_of_nonneg (show 0 ≤ step (spin N l+1) (spin N l) from Real.sqrt_nonneg _)] at hg
  rw [hg,mul_assoc (star _)]
  have hu := (norm_mul_le (star (mapTo s (N-l+1) k)) (B * mapTo s (N-l) l)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (by rw [RotationSpectrum.Magnet.star_norm]; exact map_norm s _ _))
  exact (mul_le_mul_of_nonneg_left (hu.trans ht) (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

end Squeezing.GraphSpin.Angle
