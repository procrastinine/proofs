module

public import Squeezing.TiltedSpinOptimum
public import Squeezing.QuarticThermalSpectatorSpin

@[expose] public section

/-!
# A preparation with finite-strength isotropic dimers

Each bond raises the singlet energy by κ relative to the triplet.
We work in the original spin space and split off one bond at a time
to compute the partition function in a uniform field.
-/

noncomputable section
namespace Squeezing.TiltedSpin

open ChainOperators Conjecture GuardHilbert HybridCasimir HybridGibbs
open Mixed MixedNoise GraphEnergy.Thermal ProductEnergy ProductEnergy.Collective
open GibbsSymmetry TowerIdentity
open Velocity hiding rms
open GraphCost hiding initial
open Finset
open Complex (I)
open scoped InnerProductSpace

variable {N k l : ℕ} {K T U V σ : Op N} {β J m A a p : ℝ}

namespace Dimer
open QuarticThermal.Spectator Exchange
open NormedSpace (exp)

variable {n d : ℕ} {κ h x : ℝ}

def left (n : ℕ) (i : Fin n) : Fin (2*n) := ⟨2*i.val,by omega⟩
def right (n : ℕ) (i : Fin n) : Fin (2*n) := ⟨2*i.val+1,by omega⟩

def bonds (n : ℕ) (κ : ℝ) : Op (2*n) :=
  HybridQuench.exchange (left n) (right n) (fun _ => κ/2)

def energy (n : ℕ) (κ h : ℝ) := bonds n κ - (h:ℂ) • jz (2*n)

theorem rotational (n : ℕ) (κ : ℝ) : Rotational (bonds n κ) :=
  Rotational.exchange _ _ _

theorem symmetric (n : ℕ) (κ h : ℝ) : (energy n κ h).toLinearMap.IsSymmetric := by
  have hk : star (bonds n κ) = bonds n κ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (rotational _ _).symmetric
  have hz : star (jz (2*n)) = jz (2*n) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (GraphCost.axial_symmetric _)
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  change star (energy n κ h) = _
  rw [energy,star_sub (bonds n κ) ((h:ℂ) • jz (2*n)),star_smul,hk,hz,Complex.star_def,Complex.conj_ofReal]

theorem bonds_one (κ : ℝ) :
    bonds 1 κ = (((κ/2:ℝ):ℂ) • pair (0 : Fin 2) 1) := by
  unfold bonds HybridQuench.exchange
  rw [Fin.sum_univ_one]
  rfl

theorem charge_tensor (u : Space n) (v : Space d) :
    jz (n+d) (tensor u v) = onLeft v (jz n u) + onRight u (jz d v) := by
  apply PiLp.ext
  intro x
  change ((∑ i, z x i) * (u _ * v _)) =
    (∑ i, z (fun j => x (Fin.castAdd d j)) i) * u _ * v _ +
    u _ * ((∑ i, z (fun j => x (Fin.natAdd n j)) i) * v _)
  rw [Fin.sum_univ_add]
  simp only [z]
  ring

theorem bonds_tensor (u : Space (2*n)) (v : Space 2) (κ : ℝ) :
    bonds (n+1) κ (tensor u v) =
      onLeft v (bonds n κ u) + onRight u (bonds 1 κ v) := by
  have hp (i j : Fin (2*n)) :
      pair (Fin.castAdd 2 i) (Fin.castAdd 2 j) (tensor u v) = onLeft v (pair i j u) := by
    rw [pair,pair,sub_apply,sub_apply,one_apply_eq_self,one_apply_eq_self,
      map_sub,swap_left]
    rfl
  have hq (i j : Fin 2) :
      pair (Fin.natAdd (2*n) i) (Fin.natAdd (2*n) j) (tensor u v) = onRight u (pair i j v) := by
    rw [pair,pair,sub_apply,sub_apply,one_apply_eq_self,one_apply_eq_self,
      map_sub,swap_right]
    rfl
  have hl (i : Fin n) : left (n+1) i.castSucc = Fin.castAdd 2 (left n i) := rfl
  have hr (i : Fin n) : right (n+1) i.castSucc = Fin.castAdd 2 (right n i) := rfl
  have hl' : left (n+1) (Fin.last n) = Fin.natAdd (2*n) (0:Fin 2) := rfl
  have hr' : right (n+1) (Fin.last n) = Fin.natAdd (2*n) (1:Fin 2) := rfl
  rw [bonds_one]
  change (∑ i, ((κ/2:ℝ):ℂ) • pair (left (n+1) i) (right (n+1) i)) (tensor u v) =
    onLeft v ((∑ i, ((κ/2:ℝ):ℂ) • pair (left n i) (right n i)) u) + _
  rw [Fin.sum_univ_castSucc]
  simp only [hl,hr,hl',hr',add_apply,sum_apply,smul_apply,hp,hq,map_smul,map_sum]

theorem energy_tensor (u : Space (2*n)) (v : Space 2) (κ h : ℝ) :
    energy (n+1) κ h (tensor u v) =
      onLeft v (energy n κ h u) + onRight u (energy 1 κ h v) := by
  change (bonds (n+1) κ - (h:ℂ) • jz (2*n+2)) (tensor u v) = _
  rw [sub_apply,bonds_tensor,smul_apply,charge_tensor,smul_add]
  simp only [energy,sub_apply,smul_apply,map_sub,map_smul]
  abel

def partition (A : Op N) (β : ℝ) := (basisTrace (exp ((-β:ℂ) • A))).re

theorem partition_eigen {ι : Type*} [Fintype ι] (A : Op N) (β : ℝ)
    (b : OrthonormalBasis ι ℂ (Space N)) (E : ι → ℝ)
    (he : ∀ i, A (b i) = (E i:ℂ) • b i) :
    partition A β = ∑ i, Real.exp (-β*E i) := by
  rw [partition,Ward.trace_basis _ b,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [exp_eigen _ _ ((-β:ℂ)*E i) (by rw [smul_apply,he,smul_smul]),
    inner_smul_right,inner_self_eq_norm_sq_to_K,b.norm_eq_one]
  simp [←Complex.ofReal_neg,←Complex.ofReal_mul,←Complex.ofReal_exp]

theorem partition_succ (n : ℕ) (κ h β : ℝ) :
    partition (energy (n+1) κ h) β =
      partition (energy n κ h) β * partition (energy 1 κ h) β := by
  obtain ⟨b,E,he⟩ := eigenbasis _ (symmetric n κ h)
  obtain ⟨c,F,hf⟩ := eigenbasis _ (symmetric 1 κ h)
  obtain ⟨D,hd⟩ := tensor_basis b c
  have ht (i) : energy (n+1) κ h (D i) = ((E i.1 + F i.2:ℝ):ℂ) • D i := by
    rw [hd,energy_tensor,he,hf,map_smul,map_smul,Complex.ofReal_add,add_smul]
    rfl
  rw [partition_eigen _ _ D (fun i => E i.1 + F i.2) ht,partition_eigen _ _ b E he,
    partition_eigen _ _ c F hf,Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum,mul_add,Real.exp_add]

theorem partition_pow (n : ℕ) (κ h β : ℝ) :
    partition (energy n κ h) β = partition (energy 1 κ h) β ^ n := by
  induction n with
  | zero =>
    have hc (z : ℂ) : z • (0:Op (2*0)) = 0 := by
      apply ContinuousLinearMap.ext
      intro u
      rw [smul_apply,zero_apply,smul_zero]
    have hz : energy 0 κ h = 0 := by
      have hj : jz 0 = 0 := by
        apply ContinuousLinearMap.ext
        intro v
        apply PiLp.ext
        intro x
        simp [jz]
      simp [energy,bonds,HybridQuench.exchange,hj,hc]
    rw [hz,partition,hc,NormedSpace.exp_zero]
    simp [basisTrace,Config]
  | succ n ih => rw [partition_succ,ih,pow_succ]

end Dimer

end Squeezing.TiltedSpin
