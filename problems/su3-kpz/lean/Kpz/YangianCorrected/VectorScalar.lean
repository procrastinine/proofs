import Kpz.YangianCorrected.RotationAlgebra
import Kpz.YangianCorrected.PairCentral

/-!
# Vector operators on an irreducible spin

Commuting a vector with the quadratic Casimir fixes its cross product
with the spin. Taking a second cross product then leaves only the
scalar contraction. This argument works for any representation with
nonzero scalar Casimir and scalar commutant.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric.Rotation

open Fundamental Fundamental.Braid PowerSeries Cartesian
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type} [Ring A] [Algebra ℂ A] {s : ℕ}


open Complex
variable {T X : Cartesian A} {c : ℂ}

lemma dot_commutes (h : Cartesian.Vector T T) (v : Cartesian.Vector T X) (i : Fin 3) :
    Commute (dot T X) (T i) := by
  symm
  change T i * dot T X = dot T X * T i
  rw [← sub_eq_zero,← Ring.lie_def,dot,Fin.sum_univ_three]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
    simp only [lie_add,lie_prod,h.xx,h.xy,h.xz,h.yx,h.yy,h.yz,h.zx,h.zy,h.zz,
      v.xx,v.xy,v.xz,v.yx,v.yy,v.yz,v.zx,v.zy,v.zz,zero_mul,mul_zero,
      neg_mul,mul_neg,smul_mul_assoc,mul_smul_comm] <;> abel

lemma turn_vector (v : Cartesian.Vector T X) (hc : dot T T = c • (1:A)) :
    turn T X = I • X := by
  have h (i : Fin 3) : ⁅X i,dot T T⁆ = 0 := by
    rw [hc,Ring.lie_def,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,sub_self]
  have hk (i j : Fin 3) : ⁅X i,T j⁆ = -⁅T j,X i⁆ := by
    rw [Ring.lie_def,Ring.lie_def]; abel
  have ha := v.xy
  have hb := v.yz
  have hd := v.zx
  have he := v.yx
  have hf := v.zy
  have hg := v.xz
  simp only [Ring.lie_def] at ha hb hd he hf hg
  funext i
  specialize h i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
    simp only [dot,Fin.sum_univ_three,lie_add,lie_prod,hk,v.xx,v.xy,v.xz,
      v.yx,v.yy,v.yz,v.zx,v.zy,v.zz,neg_zero,zero_mul,mul_zero,neg_neg,
      neg_mul,mul_neg,smul_mul_assoc,mul_smul_comm,
      ← smul_neg,← smul_add,zero_add,add_zero] at h <;>
    replace h := (smul_eq_zero.mp h).resolve_left I_ne_zero <;>
    apply smul_right_injective A (by norm_num : (2:ℂ) ≠ 0) <;>
    simp only [turn,LinearMap.coe_mk,AddHom.coe_mk,cross,Pi.smul_apply]
  · linear_combination (norm := module) h + hb - hf
  · linear_combination (norm := module) h + hd - hg
  · linear_combination (norm := module) h + ha - he

theorem vector_radial (h : Normalized T c I) (v : Cartesian.Vector T X) :
    radial T X = c • X := by
  have he := h.turn_square X
  rw [turn_vector v h.square, map_smul, turn_vector v h.square] at he
  linear_combination (norm := module) -he

/-- Only scalars commute with an irreducible spin. -/
theorem spin_commutant {X : Mat (SymIdx 2 s)} (h : ∀ i, Commute X (spin s i)) :
    ∃ z : ℂ, X = z • 1 := by
  refine Pair.spin_scalar s _ fun a => ?_
  change Commute _ (generators (symRep 2 s) a)
  rw [← basis_cartesian (generators (symRep 2 s))]
  change Commute _ (basis (spin s) a)
  cases a
  · exact (h 0).add_right ((h 1).smul_right I)
  · exact (h 0).sub_right ((h 1).smul_right I)
  · exact (h 2).add_right (h 2)

theorem spin_vector_scalar {Y : Cartesian (Mat (SymIdx 2 s))}
    (hs : 0 < s) (v : Cartesian.Vector (spin s) Y) :
    ∃ e : ℂ, Y = e • spin s := by
  have h := Symmetric.vector s
  obtain ⟨z,hz⟩ := spin_commutant (dot_commutes h v)
  let c : ℂ := (s:ℂ)*(s+2)/4
  have hn : c ≠ 0 := by
    have he : c = ((s:ℝ)*(s+2)/4:ℝ) := by unfold c;push_cast;rfl
    rw [he]
    exact ofReal_ne_zero.mpr (by positivity)
  have he : Normalized (spin s) c I := ⟨casimir s,h.xy,h.yz,h.zx⟩
  refine ⟨z/c, ?_⟩
  apply smul_right_injective _ hn
  dsimp only
  rw [← vector_radial he v,smul_smul,mul_div_cancel₀ _ hn]
  funext i
  rw [radial,hz,mul_smul_comm,mul_one]
  rfl

def pull (U : Aˣ) : Module.End ℂ A where
  toFun X := (↑U⁻¹:A) * X * (U:A)
  map_add' X Y := by simp [mul_add,add_mul]
  map_smul' c X := by simp

lemma pull_bracket (U : Aˣ) (X Y : A) :
    pull U ⁅X,Y⁆ = ⁅pull U X,pull U Y⁆ := by
  simp [pull,Ring.lie_def,mul_sub,sub_mul,mul_assoc]

lemma map_vector {B : Type} [Ring B] [Algebra ℂ B] {Z : Cartesian B} (f : A →ₗ[ℂ] B)
    (h : ∀ i Y, f ⁅T i,Y⁆ = ⁅Z i,f Y⁆) (v : Cartesian.Vector T X) :
    Cartesian.Vector Z (f ∘ X) := by
  constructor <;>
    simp only [Function.comp_apply,← h,v.xx,v.xy,v.xz,v.yx,v.yy,v.yz,v.zx,v.zy,v.zz,
      map_zero,map_smul,map_neg]

end Kpz.Yangian.Corrected.Symmetric.Rotation

