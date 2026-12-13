module

public import Squeezing.ProductEnergyCoins
public import Squeezing.ProductEnergyOrbit
public import Squeezing.AuxiliaryBlockRotation

@[expose] public section

/-!
# All even moments in the three principal directions

In the polarization basis the collective spin has independent biased
signs. In the charge basis its density has constant diagonal. A
quarter-turn about the polarization axis preserves the mixed product,
so the second transverse component has the same moments as the charge.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open ChainOperators Exchange HybridProduct HybridCasimir HybridGibbs Conjecture
open Mixed ThermalQuench ThermalTail GuardHilbert GraphEnergy.Thermal GraphEnergy.MeanField
open SpinBath Velocity GibbsSymmetry Ward

variable {N : ℕ} {h p : ℝ}

def deviationX (N : ℕ) (p : ℝ) := jx N - ((N*p/2:ℝ):ℂ) • (1:Op N)

theorem deviation_level (p : ℝ) (b : Config N) :
    deviationX N p (ket b) = ((level b-N*p/2:ℝ):ℂ) • ket b := by
  rw [deviationX,sub_apply,smul_apply,one_apply_eq_self,jx_eigen,←sub_smul,Complex.ofReal_sub]
  rfl

theorem deviation_even (N : ℕ) (hp : |p| ≤ 1) (k : ℕ) :
    mean (state N p 0) ((deviationX N p)^(2*k)) ≤
      BinomialMoment.C k * (2*(N:ℝ))^k := by
  obtain ⟨b,hb⟩ := ket_basis N
  have he (i : Config N) : (deviationX N p ^ (2*k)) (b i) =
      (((level i-N*p/2)^(2*k):ℝ):ℂ) • b i := by
    rw [hb,power_eigen (deviation_level p i)]
  have hw (i : Config N) : expval (state N p 0) (b i) = law p i :=
    level_expval _ _ _ (b.norm_eq_one i) (by rw [hb,state_ket])
  let q := (1+p)/2
  have hq : q ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨hl,hu⟩ := abs_le.mp hp
    constructor <;> unfold q <;> linarith
  have hd (x : Bool) : centered q x = (sgn x-p)/2 := by
    cases x <;> simp [centered,sgn,q] <;> ring
  have hh (x : Bool) : coin q x = bias p x := by
    cases x <;> simp [coin,bias,sgn,q]
    ring
  have hf := weighted_even (fun _ : Fin N => q) (fun _ => 1) (fun _ => hq) k
  have ht (i : Config N) : ∑ j, centered q (i j) = level i-N*p/2 := by
    simp only [hd,←Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,level,sub_div]
  rw [Density.mean_eigen b he]
  simp_rw [hw]
  simpa only [hh,one_mul,ht,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,law] using hf

theorem axial_moment (N : ℕ) (p : ℝ) (k : ℕ) :
    mean (state N p 0) ((jz N)^k) =
      (∑ x : Config N, (bathCharge x/2)^k)/(2:ℝ)^N := by
  let b := EuclideanSpace.basisFun (Config N) ℂ
  have he (i : Config N) : jz N (b i) = ((bathCharge i/2:ℝ):ℂ) • b i := by
    rw [show b i = _ from EuclideanSpace.basisFun_apply _ _ _,jz,diagonal_basis,
      ChainPhase.z_sum]
    push_cast
    rfl
  have hw (i : Config N) : expval (state N p 0) (b i) = 1/(2:ℝ)^N := by
    rw [show b i = _ from EuclideanSpace.basisFun_apply _ _ _]
    change (element (state N p 0) i i).re = _
    rw [←dephase_initial,dephase_element,coherent_element]
    simp only [multiplier,↓reduceIte,Finset.prod_const_one,one_mul]
    rw [←Complex.ofReal_re (1/(2:ℝ)^N)]
    push_cast
    rfl
  rw [Density.mean_eigen b (fun i => power_eigen (he i) k),Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [hw,one_div,mul_comm]; ring

theorem normal_moment (N : ℕ) (p : ℝ) (k : ℕ) :
    mean (state N p 0) ((jy N)^k) = mean (state N p 0) ((jz N)^k) := by
  let U := propagator (jx N) (Real.pi/2)
  have hu : U ∈ unitary (Op N) := propagator_unitary jx_symmetric _
  have ht : U = expo (jx N) AuxiliaryBlock.quarter := by
    unfold U propagator expo AuxiliaryBlock.quarter
    congr 2
    push_cast
    ring
  have hs : SemiconjBy U (jy N) (jz N) := by
    rw [ht]
    exact (AuxiliaryBlock.quarter_turn (spin_algebra N).2.2 (spin_algebra N).1).symm
  have hf : Commute U (state N p 0) :=
    commutes_product (propagator_commutes (Commute.refl _) _) p
  exact congrArg Complex.re (AuxiliaryBlock.trace_transfer (hf.semiconjBy.mul_right
    (hs.pow_right k)) (Unitary.mem_iff.mp hu).2 (Unitary.mem_iff.mp hu).1)

theorem spin_even (hN : 0 < N) (p : ℝ) (k : ℕ) :
    mean (state N p 0) ((jz N)^(2*k)) ≤ BinomialMoment.C k * (N:ℝ)^k ∧
    mean (state N p 0) ((jy N)^(2*k)) ≤ BinomialMoment.C k * (N:ℝ)^k := by
  rw [normal_moment,axial_moment]
  exact ⟨BinomialMoment.even hN k,BinomialMoment.even hN k⟩

theorem rms_from_fourth {T : Op N} (hs : star T = T) {ρ : Op N}
    (h : mean ρ (T^4) ≤ (N:ℝ)^2) : rms ρ (T^2) ≤ N := by
  rw [rms,Ward.prepared,star_pow,hs,←pow_add]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,h⟩

theorem principal_rms (hN : 0 < N) (h : ℝ) :
    rms (state N (Real.tanh h) 0) (deviationX N (Real.tanh h)^2) ≤ N ∧
    rms (state N (Real.tanh h) 0) (jy N^2) ≤ N ∧
    rms (state N (Real.tanh h) 0) (jz N^2) ≤ N := by
  have hx : star (jx N) = jx N :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr jx_symmetric
  have hy : star (jy N) = jy N :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (GraphCost.conjugate_symmetric N)
  have hz : star (jz N) = jz N :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (GraphCost.axial_symmetric N)
  have hd : star (deviationX N (Real.tanh h)) = deviationX N (Real.tanh h) := by
    rw [deviationX,star_sub (jx N) (((N*Real.tanh h/2:ℝ):ℂ) • (1:Op N)),
      star_smul,star_one,hx,Complex.star_def,Complex.conj_ofReal]
  have hp : |Real.tanh h| ≤ 1 := by
    have hh := Real.tanh_lt_one (-h)
    rw [Real.tanh_neg] at hh
    exact abs_le.mpr ⟨by linarith,(Real.tanh_lt_one _).le⟩
  have hc : BinomialMoment.C 2 = 3/16 := by norm_num [BinomialMoment.C]
  obtain ⟨hh,hj⟩ := spin_even hN (Real.tanh h) 2
  refine ⟨rms_from_fourth hd ((deviation_even N hp 2).trans ?_),
    rms_from_fourth hy (hj.trans ?_),rms_from_fourth hz (hh.trans ?_)⟩
  all_goals rw [hc]; nlinarith only [sq_nonneg (N:ℝ)]

end Squeezing.ProductEnergy
