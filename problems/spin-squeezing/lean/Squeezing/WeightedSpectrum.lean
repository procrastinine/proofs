module

public import Squeezing.WeightedScales

@[expose] public section

/-!
# Functional calculus on the measured torque
-/

noncomputable section
namespace Squeezing.WeightedTorque
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
variable {N : ℕ} {σ L R A B G T D : Op N} {x s t b z C K : ℝ}


structure Spectrum (T : Op N) where
  v : OrthonormalBasis (Fin (2^N)) ℂ (Space N)
  e : Fin (2^N) → ℝ
  level : ∀ i, T (v i) = (e i:ℂ) • v i

def diagonalize (h : T.toLinearMap.IsSymmetric) : Spectrum T :=
  Classical.choice <| by
    obtain ⟨v,e,hv⟩ := eigenbasis T h
    exact ⟨v,e,hv⟩

namespace Spectrum
variable (a : Spectrum T)

def eval (f : ℝ → ℝ) := Velocity.spectral a.v (fun i => f (a.e i))

theorem action (f : ℝ → ℝ) (j) : a.eval f (a.v j) = (f (a.e j):ℂ) • a.v j := spectral_level _ _ _

theorem size (i) : |a.e i| ≤ ‖T‖ := by
  have hh := T.le_opNorm (a.v i)
  rwa [a.level,norm_smul,a.v.norm_eq_one,mul_one,mul_one,Complex.norm_real,Real.norm_eq_abs] at hh

theorem symm (f : ℝ → ℝ) : (a.eval f).toLinearMap.IsSymmetric :=
  fun v w => (spectral_move _ _ v w).symm

theorem adjoint (f : ℝ → ℝ) : star (a.eval f) = a.eval f :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (a.symm f)

theorem norm_le {f : ℝ → ℝ} (hC : 0 ≤ C) (h : ∀ x, |f x| ≤ C) : ‖a.eval f‖ ≤ C :=
  spectral_norm _ hC fun _ => h _

theorem ident : a.eval id = T :=
  on_basis a.v fun i => by rw [a.action,a.level];rfl

theorem one : a.eval (fun _ => 1) = 1 :=
  on_basis a.v fun i => by rw [a.action,Complex.ofReal_one,one_smul,one_apply_eq_self]

theorem sub (f g : ℝ → ℝ) : a.eval (fun x => f x-g x) = a.eval f-a.eval g :=
  on_basis a.v fun i => by rw [a.action,sub_apply,a.action,a.action,Complex.ofReal_sub,sub_smul]

theorem add (f g : ℝ → ℝ) : a.eval (fun x => f x+g x) = a.eval f+a.eval g :=
  on_basis a.v fun i => by rw [a.action,add_apply,a.action,a.action,Complex.ofReal_add,add_smul]

theorem mul (f g : ℝ → ℝ) : a.eval (fun x => f x*g x) = a.eval f*a.eval g :=
  on_basis a.v fun i => by
    rw [a.action,mul_apply_eq_comp,a.action,map_smul,a.action,Complex.ofReal_mul,smul_smul,
      mul_comm (f (a.e i):ℂ)]

theorem square (f : ℝ → ℝ) : a.eval (fun x => (f x)^2) = (a.eval f)^2 := by
  simp only [sq,a.mul]

theorem scale (z : ℝ) (f : ℝ → ℝ) : a.eval (fun x => z*f x) = (z:ℂ) • a.eval f :=
  on_basis a.v fun i => by
    rw [a.action,smul_apply,a.action,Complex.ofReal_mul,smul_smul]

theorem sum (m : ℕ) (f : ℕ → ℝ → ℝ) :
    a.eval (fun x => ∑ i ∈ Finset.range m, f i x) =
      ∑ i ∈ Finset.range m, a.eval (f i) :=
  on_basis a.v fun i => by
    rw [a.action,sum_apply,Complex.ofReal_sum,Finset.sum_smul]
    simp only [a.action]

theorem commute (f g : ℝ → ℝ) : Commute (a.eval f) (a.eval g) := by
  change a.eval f * a.eval g = a.eval g * a.eval f
  rw [←a.mul,←a.mul]
  exact congrArg a.eval (funext fun _ => mul_comm _ _)

theorem commute_id (f : ℝ → ℝ) : Commute T (a.eval f) := by
  have h := a.commute id f
  rwa [a.ident] at h

end Spectrum

end Squeezing.WeightedTorque
