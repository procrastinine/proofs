import Kpz.Hubbard.PairHom
import Kpz.YangianCorrected.CoordinateSpin
import Kpz.ThermalCorrected.PatternTests

/-!
# The corrected spin charge of the Hubbard chain

The spin current of a bond divided by the interaction strength is a correction of the ordered pairs of spins. Together with multiples of the spin of single sites it is a pattern of local
corrections for which the relation of the spin Yangian is valid on every interval.
-/

noncomputable section
namespace Kpz.Hubbard
open Finset Matrix Kpz.Lax Kpz.Yangian Kpz.ThermalState Kpz.Yangian.Corrected Kpz.Rows Kpz.ThermalTransport.Auxiliary Kpz.ThermalTransport.FiniteRow Kpz.ThermalTransport.FiniteRow.SpinMoment Kpz.ThermalState.Block
open Axis Complex
attribute [local instance 100] LieRing.ofAssociativeRing

section Coordinates
variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

theorem cartesian_map (g : A →ₗ[ℂ] B) (q : Triple A) (i : Fin 3) : g (cartesian q i) = cartesian (fun a => g (q a)) i := by
  fin_cases i <;> simp [cartesian,axes]

theorem cartesian_zero (g : A →ₗ[ℂ] B) {q : Triple A} (h : ∀ a, g (q a) = 0) (i : Fin 3) : g (cartesian q i) = 0 := by
  rw [cartesian_map]
  simp only [h]
  fin_cases i <;> simp [cartesian,axes]

/-- An operator that commutes with the raising, lowering and diagonal components commutes with the spin components. -/
theorem commute_cartesian {X : B} (g : A →ₗ[ℂ] B) {q : Triple A} (h : ∀ a, Commute X (g (q a))) (i : Fin 3) : Commute X (g (cartesian q i)) :=
  sub_eq_zero.mp (cartesian_zero ((LinearMap.mulLeft ℂ X-LinearMap.mulRight ℂ X).comp g) (fun a => sub_eq_zero.mpr (h a)) i)

theorem cartesian_star [StarRing A] [StarModule ℂ A] {q : Triple A} (h₁ : star (q e) = q f) (h₂ : star (q h) = q h) (i : Fin 3) : star (cartesian q i) = cartesian q i := by
  have h₃ : star (q f) = q e := by rw [← h₁,star_star]
  have hc : star ((2:ℂ)⁻¹) = 2⁻¹ := by simp
  fin_cases i <;> simp only [cartesian,axes,star_smul,hc,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,star_add,star_neg,star_sub,h₁,h₂,h₃]
  · rw [add_comm]
  · congr 1
    rw [show star I = -I from Complex.conj_I]
    module

end Coordinates

/-- The spin matrices of a site. -/
def spin : Cartesian (One 4) := cartesian fun a => cast (spinTable a)

theorem spin_basis : Cartesian.basis spin = fun a => cast (spinTable a) := basis_cartesian _

theorem spin_real (i : Fin 3) : (spin i)ᴴ = spin i :=
  cartesian_star (q:=fun a => cast (spinTable a)) ((cast_transpose raise).symm.trans (congrArg cast (by decide : raiseᵀ = lower)))
    ((cast_transpose weight).symm.trans (congrArg cast (by decide : weightᵀ = weight))) i

theorem spin_table : Spin (fun a => cast (spinTable a)) := by
  have k (a b : Axis) (C : Site) (hC : spinTable a*spinTable b-spinTable b*spinTable a = C) : ⁅cast (spinTable a),cast (spinTable b)⁆ = cast C := by
    rw [Ring.lie_def,← map_mul,← map_mul,← map_sub,hC]
  have two (X : Site) : 2*cast X = cast (2*X) := by rw [map_mul,map_ofNat]
  constructor <;> (try simp only [two,← map_neg])
  · exact (k e e 0 (by decide)).trans (map_zero _)
  · exact k e f _ (by decide)
  · exact k e h _ (by decide)
  · exact k f e _ (by decide)
  · exact (k f f 0 (by decide)).trans (map_zero _)
  · exact k f h _ (by decide)
  · exact k h e _ (by decide)
  · exact k h f _ (by decide)
  · exact (k h h 0 (by decide)).trans (map_zero _)

theorem spin_vector : Cartesian.Vector spin spin := spin_table.coordinates

variable {n : ℕ}

/-- An operator on a site as a linear function of the matrix. -/
def locHom (x : Fin n) : One 4 →ₗ[ℂ] Obs 4 n where
  toFun := loc x
  map_add' := loc_add x
  map_smul' := loc_smul x

/-- The current of a bond with a coefficient. -/
def bondTerm (U : ℝ) : Cartesian (Obs 4 2) := cartesian fun a => (I/U)•base (cur (flip a))

set_option maxRecDepth 100000 in
theorem cur_transpose : (cur ee)ᵀ = -cur ff ∧ (cur hh)ᵀ = -cur hh := by decide +kernel

theorem bondTerm_real (U : ℝ) (i : Fin 3) : (bondTerm U i)ᴴ = bondTerm U i := by
  have hc : star (I/(U:ℂ)) = -(I/U) := by simp [neg_div]
  refine cartesian_star (q:=fun a => (I/U)•base (cur (flip a))) ?_ ?_ i
  · change ((I/(U:ℂ))•base (cur ee))ᴴ = (I/(U:ℂ))•base (cur ff)
    rw [conjTranspose_smul,← base_transpose,cur_transpose.1,map_neg,hc,neg_smul,smul_neg,neg_neg]
  · change ((I/(U:ℂ))•base (cur hh))ᴴ = (I/(U:ℂ))•base (cur hh)
    rw [conjTranspose_smul,← base_transpose,cur_transpose.2,map_neg,hc,neg_smul,smul_neg,neg_neg]

theorem pairHom_two : pairHom (n:=2) (x:=0) le_rfl = base := by
  exact RingHom.ext fun X => padL_self 0 2 (base X)

theorem bondTerm_vector (U : ℝ) : Cartesian.Vector (fun i => sumSpin (spin i) 2) (bondTerm U) := by
  have h₁ : (fun i => sumSpin (spin i) 2) = cartesian ((modes 2).triple (single 0 0 1+single 1 1 1)) := by
    funext i
    rw [Modes.triple_add]
    have k (x : Fin 2) : loc x (spin i) = cartesian ((modes 2).triple (single x x 1)) i := by
      refine (cartesian_map (locHom x) (fun a => cast (spinTable a)) i).trans (congrArg (cartesian · i) (funext fun a => ?_))
      rw [triple_site,one_smul]
      rfl
    have hc (p q : Triple (Obs 4 2)) : cartesian (p+q) i = cartesian p i+cartesian q i := by
      fin_cases i <;> simp only [cartesian,axes,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Pi.add_apply] <;> module
    rw [hc,← k,← k]
    exact Fin.sum_univ_two _
  have h₂ : bondTerm U = cartesian ((modes 2).triple (bondMatrix (n:=2) (x:=0) le_rfl (I/U))) := by
    refine congrArg cartesian (funext fun a => ?_)
    rw [triple_bond,pairHom_two]
  rw [h₁,h₂]
  refine ((modes 2).triple_covariant ?_ ?_).coordinates <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [bondMatrix,Matrix.mul_apply,Matrix.single_apply]

/-- The correction of the ordered pairs of spins in the Hubbard chain. -/
def spinPattern (U : ℝ) : Pattern spin Unit where
  width _ := 2
  positive _ := by decide
  term _ := bondTerm U
  hermitian _ := bondTerm_real U
  vector _ := bondTerm_vector U
  real := spin_real
  spin := spin_vector

end Kpz.Hubbard
