module

public import Squeezing.GraphSpinQuenchAcceleration

@[expose] public section

/-!
# Mutually orthogonal spin flips in the polarized basis
-/

noncomputable section
namespace Squeezing.GraphSpin.Quench
open ChainOperators GuardHilbert GraphEnergy HybridCasimir SpinTraces OAT
  GraphDynamics Conjecture GibbsSymmetry
open scoped InnerProductSpace
open Finset
open Complex (I)
open Sharp (bilinear)
open WeightedTorque (spin_total)

variable {N : ℕ} {T U D : Mat N} {A B : Single} {i j k : Fin N}

open Radius (ket_up)
open Exchange HybridProduct

def single (i : Fin N) := ChainOperators.flip i (fun _ => true)
def double (i j : Fin N) := ChainOperators.flip i (single j)
def three (i j k : Fin N) := ChainOperators.flip i (double j k)

theorem single_iff (i j : Fin N) : single i = single j ↔ i=j := by
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  by_contra he
  have hi := congrFun h i
  simp [single,ChainOperators.flip,he] at hi

theorem double_ne (hij : i ≠ j) : (fun _ => true) ≠ double i j := by
  intro h
  have hi := congrFun h i
  simp [double,single,ChainOperators.flip,hij] at hi

theorem double_iff (hij : i ≠ j) (k l : Fin N) :
    double i j = double k l ↔ (k=i ∧ l=j) ∨ (k=j ∧ l=i) := by
  constructor
  · intro h
    have hr (a : Fin N) (ha : double i j a = false) : a=k ∨ a=l := by
      by_contra! he
      rw [h] at ha
      simp [double,single,ChainOperators.flip,he.1,he.2] at ha
    have hi := hr i (by simp [double,single,ChainOperators.flip,hij])
    have hj := hr j (by simp [double,single,ChainOperators.flip,hij.symm])
    grind
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · rfl
  funext a
  by_cases hi : a=l
  · subst a
    simp [double,single,ChainOperators.flip,hij]
  simp [double,single,ChainOperators.flip,hi]

theorem y_ket (i : Fin N) (b : Config N) (h : b i = true) :
    site Y i (ket b) = (-(I/2)) • ket (ChainOperators.flip i b) := by
  rw [site,smul_apply,FieldGround.Layers.y_flip_site,smul_apply,sy_action,cy,h]
  simp only [ThermalQuench.sgn,ite_true,Complex.ofReal_one]
  module

theorem single_y (i : Fin N) : site Y i (plusX N) = (-(I/2)) • ket (single i) := by
  rw [←ket_up,y_ket _ _ rfl]
  rfl

theorem single_z (i : Fin N) : site Z i (plusX N) = (1/2:ℂ) • ket (single i) := by
  rw [←ket_up,site,smul_apply,DiffuseSpin.z_flips]
  rfl

theorem double_y (hij : i ≠ j) :
    site Y i (site Y j (plusX N)) = (-(1/4):ℂ) • ket (double i j) := by
  rw [single_y,map_smul,y_ket _ _ (by simp [single,ChainOperators.flip,hij]),
    smul_smul,neg_mul_neg,div_mul_div_comm,Complex.I_mul_I,double]
  norm_num

theorem three_y (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    site Y i (site Y j (site Y k (plusX N))) = (I/8) • ket (three i j k) := by
  rw [double_y hjk,map_smul,y_ket _ _ (by simp [double,single,ChainOperators.flip,hij,hik]),
    three]
  module

theorem row_inner_z (u v : Fin N → ℝ) :
    ⟪row Z u (plusX N),row Z v (plusX N)⟫_ℂ = ((∑ i, u i*v i:ℝ):ℂ)/4 := by
  simp only [row,sum_apply,smul_apply,single_z,sum_inner,inner_sum,inner_smul_left,
    inner_smul_right,ket_inner,single_iff,Complex.conj_ofReal,map_div₀,map_one,
    map_ofNat,Complex.ofReal_sum,Complex.ofReal_mul,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · rw [ite_eq_left rfl]
    ring
  · intro j _ hj
    simp [hj]
  simp

theorem row_norm_z (u : Fin N → ℝ) :
    ‖row Z u (plusX N)‖^2 = (∑ i, u i^2)/4 := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),row_inner_z]
  simp only [RCLike.re_to_complex,Complex.div_ofNat_re,Complex.ofReal_re,sq]

theorem row_norm_y (u : Fin N → ℝ) :
    ‖row Y u (plusX N)‖^2 = (∑ i, u i^2)/4 := by
  have he : row Z u (plusX N) = I • row Y u (plusX N) := by
    simp only [row,sum_apply,smul_apply,z_up,smul_sum]
    exact sum_congr rfl fun _ _ => by module
  rw [←row_norm_z,he,norm_smul,Complex.norm_I,one_mul]

end Squeezing.GraphSpin.Quench
