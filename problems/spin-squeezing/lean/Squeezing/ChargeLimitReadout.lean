module

public import Squeezing.ChargeLimitRamp
public import Squeezing.GraphEnergyMeanSignal

@[expose] public section

/-!
# Reading a transverse spin on a selected set of charges
-/

noncomputable section
namespace Squeezing.ChargeLimit
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity hiding prepared
open Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
open GibbsSymmetry Exchange FieldRotation HybridProduct SignedReadout ThermalTail SpinBath OAT
open Filter
open scoped Topology
variable {N : ℕ} {σ L R A B G T U F H : Op N} {p x h s t b z C u v q : ℝ}


theorem screen_size (hu : U ∈ unitary (Op N)) (hz : Commute U (jz N)) (p u : ℝ)
    (h : 0 ≤ evolve U (state N p 0)) :
    prepared (evolve U (state N p 0)) (screen N u) = Real.sqrt (mass N u) := by
  have he : star (screen N u) = screen N u :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (symmetric N u)
  rw [←Real.sqrt_sq (prepared_nonneg (σ:=evolve U (state N p 0)) (A:=screen N u)),
    prepared_sq h,he,←sq,screen,square_filter,moved_profile hu hz]
  rfl

theorem sandwich (hp : 0 ≤ σ) (hf : F.toLinearMap.IsSymmetric) (A : Op N) :
    |mean σ (F * A * F)| ≤ prepared σ F * prepared σ (A * F) := by
  have he : star F = F := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hf
  rw [mul_assoc]
  simpa only [he] using prepared_inner (A:=F) (B:=A*F) hp

theorem selected_y (hu : U ∈ unitary (Op N)) (hz : Commute U (jz N))
    (hp : 0 < p) (hb : p ≤ 1) (h : 0 ≤ evolve U (state N p 0)) (u : ℝ) :
    |mean (evolve U (state N p 0)) (screen N u*jy N*screen N u)| ≤
      N*p/2 * mass N u + 1/(2*p) := by
  rcases hb.eq_or_lt with rfl|ht
  · have hi := (sandwich h (symmetric N u) (jy N)).trans
      (mul_le_mul_of_nonneg_left (prepared_mul h) prepared_nonneg)
    have hn : ‖jy N‖ ≤ N/2 := transverse_norm N 1 0 (by norm_num)
    rw [screen_size hu hz _ _ h,mul_left_comm,←sq,Real.sq_sqrt (mass_nonneg N u)] at hi
    rw [mul_one (N:ℝ)]
    exact hi.trans ((mul_le_mul_of_nonneg_right hn (mass_nonneg _ _)).trans
      (le_add_of_nonneg_right (by norm_num)))
  have hi := filter_y hu hp ht (symmetric N u) (screen_norm N u)
  dsimp only at hi
  rw [screen,square_filter,moved_profile_x hu hz] at hi
  exact hi

theorem selected_noise (hp : 0 ≤ σ) (ht : basisTrace σ = 1) (u a b : ℝ) :
    |mean σ (screen N u * transverse N a b * screen N u)| ≤ prepared σ (screen N u) *
      (prepared σ (transverse N a b) + |a| *Real.sqrt N) := by
  let S := screen N u
  let T := transverse N a b
  let K := jy N * S - S * jy N
  have hh : T*S = S*T + (a:ℂ) • K := by
    have hc : jz N * S = S * jz N := (Axial.profile_charge _ _).symm.eq
    rw [show T = (a:ℂ) • jy N + (b:ℂ) • jz N from HybridCasimir.transverse_split N a b,
      add_mul,mul_add,scalar_mul,scalar_mul,mul_scalar,mul_scalar,hc]
    unfold K
    rw [smul_sub]
    abel
  refine (sandwich hp (symmetric N u) T).trans
    (mul_le_mul_of_nonneg_left ?_ prepared_nonneg)
  change prepared σ (T*S) ≤ _
  rw [hh]
  apply (prepared_add hp).trans
  rw [prepared_smul hp,Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add ((prepared_mul hp).trans (mul_le_of_le_one_left prepared_nonneg
    (screen_norm _ _))) (mul_le_mul_of_nonneg_left ((prepared_le_norm hp ht).trans
      (screen_comm N u)) (abs_nonneg _))

theorem screen_bound (hu : U ∈ unitary (Op N)) (hz : Commute U (jz N))
    (hp : 0 < p) (hb : p ≤ 1) (d : Centered (evolve U (state N p 0))) (u a b : ℝ) :
    let η := evolve U (state N p 0)
    |b| * (u*Real.sqrt N/2*mass N u) ≤
      |a| * (N*p/2 * mass N u + 1/(2*p)) +
      Real.sqrt (mass N u) * (prepared η (transverse N a b) + |a| *Real.sqrt N) := by
  let S := screen N u
  let η := evolve U (state N p 0)
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr d.size
  have he : mean η (S * transverse N a b * S) =
      a * mean η (S * jy N * S) + b * mean η (S * jz N * S) := by
    rw [HybridCasimir.transverse_split,mul_add,add_mul,mul_scalar,mul_scalar,scalar_mul,
      scalar_mul,mean_add,mean_scale,mean_scale]
    rfl
  have hh := selected_noise d.positive d.trace u a b
  rw [screen_size hu hz _ _ d.positive,he] at hh
  have hi := mul_le_mul_of_nonneg_left ((q_test hu hz hn p u).trans (le_abs_self _)) (abs_nonneg b)
  rw [←abs_mul] at hi
  have hy := mul_le_mul_of_nonneg_left (selected_y hu hz hp hb d.positive u) (abs_nonneg a)
  rw [←abs_mul] at hy
  have hs (x y : ℝ) : |y| ≤ |x| + |x+y| := by
    have h := abs_sub (x+y) x
    rwa [add_sub_cancel_left,add_comm (|x+y|)] at h
  exact hi.trans ((hs _ _).trans (add_le_add hy hh))

end Squeezing.ChargeLimit
