module

public import Squeezing.GraphEnergyGaussianIntensity
public import Squeezing.WeightedGibbs

@[expose] public section

/-!
# Exact drift and the thermal transition error

The energy gap of a raising transition has a deterministic part fixed by
the easy-plane anisotropy. Its squared error under either orientation of
the Gibbs weight is bounded by the laboratory torque.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open GraphDynamics Layer.Thermal RotationSpectrum TowerIdentity ProductEnergy
open GibbsSymmetry
variable {N : ℕ} {P : Mat N} {J Jz β m c z D : ℝ} {w : Magnet N}

def velocity (b : w.Frame) (β : ℝ) (i j : b.ι) :=
  β*(b.E j-b.E i) / step N

def shiftError (b : w.Frame) (β a : ℝ) (i j : b.ι) :=
  velocity b β i j - a*(charge b i+step N/2)

def pair (b : w.Frame) (β : ℝ) (i j : b.ι) :=
  (b.prob β i+b.prob β j)*b.strength i j

def residue (J Jz : ℝ) (P : Mat N) :=
  comm (xxz 0 J Jz (P-uniform N)) (raising N)

theorem residue_star (J Jz : ℝ) (P : Mat N) :
    star (residue J Jz P) = -comm (xxz 0 J Jz (P-uniform N)) (lowering N) := by
  let B := xxz 0 J Jz (P-uniform N)
  have hb : star B = B := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (ferro_symm _ _ _)
  change star (B*raising N-raising N*B) = -(B*lowering N-lowering N*B)
  rw [star_sub (B*raising N) (raising N*B),star_mul,star_mul,hb,
    show star (raising N) = lowering N from Spin.bare_star N,neg_sub]

theorem residue_eq (J Jz : ℝ) (P : Mat N) :
    residue J Jz P = (system J Jz P).deriv (raising N) -
      raising N * frequency N (J-Jz) 1 := by
  have hr := ProductEnergy.rotational N J
  have hi : Commute (ProductEnergy.exchange N J) (raising N) :=
    hr.x.add_right (HybridQuench.commute_scalar hr.y.symm Complex.I).symm
  change _ = comm (xxz 0 J Jz P) (raising N) - _
  rw [←(raising_charged N).ideal,←invariant_comm hi (GraphCost.ideal N (J-Jz)),←ProductEnergy.reference,
    xxz_split]
  let A := ProductEnergy.reference N J (J-Jz)
  let B := xxz 0 J Jz (P-uniform N)
  let L := raising N
  change B*L-L*B = (A+B)*L-L*(A+B) - (A*L-L*A)
  rw [add_mul,mul_add,add_sub_add_comm,add_sub_cancel_left]

theorem frequency_level (b : (system J Jz P).Frame) (i : b.ι) (a : ℝ) :
    frequency N a 1 (b.B i) =
      ((a*step N*(charge b i + step N/2):ℝ):ℂ) • b.B i := by
  have hq : jz N (b.B i) = (b.charge i:ℂ) • b.B i := b.hq i
  have hh : a*step N*(charge b i + step N/2) =
      a/(2*N)*(b.charge i+b.charge i+1) := by
    rw [charge,show a*step N*(step N*b.charge i+step N/2) =
      a*(step N)^2*(b.charge i+1/2) by ring,step_sq]
    ring
  rw [hh,frequency,Complex.ofReal_one,one_smul,one_smul,smul_apply,add_apply,
    add_apply,hq,one_apply_eq_self]
  push_cast
  module

theorem residue_entry (b : (system J Jz P).Frame) (i j : b.ι) :
    b.entry (residue J Jz P) i j =
      (((b.E j-b.E i)-(J-Jz)*step N*(charge b i + step N/2):ℝ):ℂ) *
        b.entry (raising N) i j := by
  have he := b.entry_deriv (raising N) i j
  rw [residue_eq,Magnet.Frame.entry,sub_apply,mul_apply_eq_comp,frequency_level,
    map_smul,inner_sub_right,inner_smul_right,Complex.ofReal_sub,sub_mul (_:ℂ)]
  exact congrArg₂ (· - ·) he rfl

theorem shift_entry (b : (system J Jz P).Frame) (hn : 0 < N) (β : ℝ) (i j : b.ι) :
    (shiftError b β (β*(J-Jz)) i j:ℂ) * b.entry (system J Jz P).A i j =
      ((β*step N:ℝ):ℂ) * b.entry (residue J Jz P) i j := by
  have hx : b.entry (system J Jz P).A i j =
      (((N:ℝ)⁻¹:ℝ):ℂ) * b.entry (raising N) i j := by
    change b.entry (Spin.plane N 1) i j = _
    rw [Magnet.Frame.entry,Spin.plane,smul_apply,inner_smul_right,one_mul,
      Complex.ofReal_inv]
    rfl
  have hs : shiftError b β (β*(J-Jz)) i j * (N:ℝ)⁻¹ =
      β*step N*((b.E j-b.E i)-(J-Jz)*step N*(charge b i + step N/2)) := by
    have ht := step_pos hn
    rw [shiftError,velocity,←step_sq]
    field_simp
  rw [hx,residue_entry,←mul_assoc,←mul_assoc,←Complex.ofReal_mul,←Complex.ofReal_mul,hs]

theorem shift_square (b : (system J Jz P).Frame) (hn : 0 < N) (β : ℝ) (i j : b.ι) :
    pair b β i j * shiftError b β (β*(J-Jz)) i j^2 =
      (β*step N)^2 * ((b.prob β i+b.prob β j)*‖b.entry (residue J Jz P) i j‖^2) := by
  have hh := congrArg (fun z : ℂ => ‖z‖^2) (shift_entry b hn β i j)
  simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hh
  unfold pair Magnet.Frame.strength
  linear_combination (b.prob β i+b.prob β j) * hh

theorem pair_pos (b : w.Frame) (β : ℝ) (i j : b.ι) : 0 ≤ pair b β i j :=
  mul_nonneg (add_nonneg (b.prob_pos _ _).le (b.prob_pos _ _).le) (sq_nonneg _)

theorem pair_sum (b : (system J Jz P).Frame) (hn : 0 < N) (β : ℝ) :
    (∑ i, ∑ j, pair b β i j) ≤ 2 := by
  have hr := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_of_le_one_right (b.prob_pos β i).le (row_one b hn i)
  have hc := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_of_le_one_right (b.prob_pos β i).le (col_one b hn i)
  simp only [row,col,b.prob_sum,Finset.mul_sum] at hr hc
  rw [Finset.sum_comm] at hc
  simp only [pair,add_mul,Finset.sum_add_distrib]
  linarith only [hr,hc]

def torqueCost (J Jz β c : ℝ) := WeightedTorque.prefactor J Jz β c (Sharp.limit J Jz β c)

def TorqueBound (P : Mat N) (J Jz β B : ℝ) : Prop :=
  let H := xxz 0 J Jz (P-uniform N)
  let ρ := base (xxz 0 J Jz P) β
  rms ρ (torque H (jx N)) ≤ B ∧ rms ρ (torque H (jy N)) ≤ B

variable {B R : ℝ}

theorem TorqueBound.residue_square (ht : TorqueBound P J Jz β B) :
    gibbs (xxz 0 J Jz P) (Magnet.width (residue J Jz P)) β ≤
      8 * B^2 := by
  have d := gibbs_density (ferro_symm J Jz P) β
  obtain ⟨hx,hy⟩ := WeightedTorque.cartesian d.positive ht.1 ht.2
  have he : rms (base (xxz 0 J Jz P) β) (star (residue J Jz P)) ≤
      2*B := by
    rw [residue_star,← neg_one_smul ℂ,ProductEnergy.rms,Ward.prepared_smul d.positive,
      norm_neg,norm_one,one_mul]
    exact hy
  have ha : rms (base (xxz 0 J Jz P) β) (residue J Jz P) ≤
      2*B := hx
  have hs := add_le_add (pow_le_pow_left₀ Ward.prepared_nonneg ha 2)
    (pow_le_pow_left₀ Ward.prepared_nonneg he 2)
  rw [Ward.prepared_sq d.positive,Ward.prepared_sq d.positive,star_star,←mean_add,
    base_mean (ferro_symm _ _ _)] at hs
  rw [Magnet.width]
  linarith only [hs]

theorem TorqueBound.shifted_residual (ht : TorqueBound P J Jz β B)
    (b : (system J Jz P).Frame) (hn : 0 < N) :
    ∑ i, ∑ j, pair b β i j * shiftError b β (β*(J-Jz)) i j ^ 2 ≤
      8 * (β * step N * B)^2 := by
  simp only [shift_square b hn,←Finset.mul_sum,←b.symmetrized]
  have hh := ht.residue_square
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg (β*step N))).trans_eq (by ring)

theorem TorqueBound.gap_residual (htq : TorqueBound P J Jz β (B*R))
    (b : (system J Jz P).Frame) (hn : 0 < N) (hr : 1 ≤ R) :
    ∑ i, ∑ j, pair b β i j * (velocity b β i j - β*(J-Jz)*charge b i)^2 ≤
      (16*(β*B)^2 + (β*(J-Jz))^2) * (step N * R)^2 := by
  let a := β*(J-Jz)
  have ht (i j : b.ι) : pair b β i j * (velocity b β i j - a*charge b i)^2 ≤
      2 * (pair b β i j * shiftError b β a i j ^ 2) +
        (a*step N)^2/2 * pair b β i j := by
    have hh : (velocity b β i j - a*charge b i)^2 ≤
        2 * shiftError b β a i j ^ 2 + (a*step N)^2/2 := by
      unfold shiftError
      linarith only [sq_nonneg (velocity b β i j - a*charge b i - a*step N)]
    linarith only [mul_le_mul_of_nonneg_left hh (pair_pos b β i j)]
  have he := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => ht i j
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at he
  apply he.trans
  have hs := mul_le_mul_of_nonneg_left (pair_sum b hn β) (sq_nonneg (a*step N))
  have hk := mul_le_mul_of_nonneg_left (one_le_pow₀ hr (n:=2))
    (sq_nonneg (a*step N))
  unfold a at hs hk ⊢
  linarith only [htq.shifted_residual b hn,hs,hk]

theorem residue_square (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) :
    gibbs (xxz 0 J Jz P) (Magnet.width (residue J Jz P)) β ≤
      8 * (torqueCost J Jz β c * rate P)^2 :=
  TorqueBound.residue_square (WeightedTorque.thermal h hg hc hz hj hβ hm hn)

theorem shifted_residual (b : (system J Jz P).Frame)
    (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) :
    ∑ i, ∑ j, pair b β i j * shiftError b β (β*(J-Jz)) i j ^ 2 ≤
      8 * (β * torqueCost J Jz β c * (step N * rate P))^2 := by
  have ht : TorqueBound P J Jz β (torqueCost J Jz β c * rate P) :=
    WeightedTorque.thermal h hg hc hz hj hβ hm hn
  exact (ht.shifted_residual b hn).trans_eq (by ring)

def gapCost (J Jz β c : ℝ) :=
  16*(β*torqueCost J Jz β c)^2 + (β*(J-Jz))^2

theorem gap_residual (b : (system J Jz P).Frame)
    (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) :
    ∑ i, ∑ j, pair b β i j * (velocity b β i j - β*(J-Jz)*charge b i)^2 ≤
      gapCost J Jz β c * (step N * rate P)^2 := by
  have ht : TorqueBound P J Jz β (torqueCost J Jz β c * rate P) :=
    WeightedTorque.thermal h hg hc hz hj hβ hm hn
  exact ht.gap_residual b hn (rate_one hn P)

end Squeezing.GraphEnergy.Gaussian
