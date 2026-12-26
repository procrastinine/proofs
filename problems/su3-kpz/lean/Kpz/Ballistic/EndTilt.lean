import Kpz.Ballistic.Tilt

/-!
# Varying the field at the physical end and on the register

Distribute the additional field over the right spins of the bonds.
The missing spin and the register form a single local insertion,
so the step estimates for one attached end apply along this path.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}
variable {R : Gate α d} {Q P : Matrix α α ℂ}
open Kpz.ThermalHierarchy
namespace Boundary

def exponent (η : Bond d) (X : Term α d) (n : ℕ) := free η α n + thA 0 X

def sample (η : Bond d) (X E : Term α d) (Q : Matrix α α ℂ) (q : One d) (n : ℕ) :=
  Tilt.mean (exponent η X n) (fullCharge Q q (n+1)) (thA 0 E)

def derivative (η : Bond d) (X E : Term α d) (Q : Matrix α α ℂ) (q : One d) (n : ℕ) :=
  Tilt.first (exponent η X n) (fullCharge Q q (n+1)) (thA 0 E)

def second (η : Bond d) (X E : Term α d) (Q : Matrix α α ℂ) (q : One d) (n : ℕ) :=
  Tilt.second (exponent η X n) (fullCharge Q q (n+1)) (thA 0 E)

omit [Nonempty α] in
lemma herm (η : Bond d) (hx : Xᴴ = X) (n : ℕ) : (exponent η X n)ᴴ = exponent η X n := by
  rw [exponent,conjTranspose_add,free_herm,← thA_conjTranspose,hx]

omit [Nonempty α] in
lemma tilt_eq (η : Bond d) (X : Term α d) (Q : Matrix α α ℂ) (hq : qᴴ = q) (n : ℕ) (t : ℝ) :
    tilt (exponent η X n) 1 (fullCharge Q q (n+1)) (-t) =
      exponent (affineBond η (shiftedBond hq) (-t)) (X + ((-t:ℝ):ℂ) • localCharge Q q) n := by
  rw [tilt,one_smul,← Complex.coe_smul,exponent,exponent,Auxiliary.free,Auxiliary.free,affineBond_HZ,
    shiftedBond_HZ,map_add,map_smul,map_add,map_smul,localCharge,map_add,thA_aux,thA_site,
    fullCharge,chargeOn,Fin.sum_univ_succ,map_add,smul_add,smul_add,smul_add]
  abel

lemma sample_steps (η : Bond d) (Q : Matrix α α ℂ) (hq : qᴴ = q) (K : ℝ) (_hk : 0 ≤ K) :
    ∃ L : Rate, ∀ X E : Term α d, Xᴴ = X → Qᴴ = Q → ‖X‖+‖E‖ ≤ K →
      ∀ t : ℝ, |t| ≤ 2 → L.Controls (fun n => sample η X E Q q n t) := by
  let Y := localCharge Q q
  let T := max (‖η.h‖ + 2 * ‖(shiftedBond hq).h‖) (K + 2 * ‖Y‖)
  obtain ⟨C,r,hc,hr,hr',h⟩ := observable_steps (α:=α) (d:=d) T (by unfold T; positivity)
  refine ⟨⟨C,r,hc,hr,hr'⟩,fun X E hx hQ hK t ht n hn => ?_⟩
  let U := affineBond η (shiftedBond hq) (-t)
  let Z := X + ((-t:ℝ):ℂ) • Y
  have hz : Zᴴ = Z := by
    simp only [Z,Y,localCharge,conjTranspose_add,conjTranspose_smul,conjTranspose_siteHom,
      conjTranspose_auxHom,Complex.star_def,Complex.conj_ofReal,hq,hQ,hx]
  have hu : ‖U.h‖ ≤ T := by
    rw [affineBond_h]
    refine (norm_add_le _ _).trans (le_trans ?_ (le_max_left _ _))
    rw [norm_smul,norm_neg,Real.norm_eq_abs]
    gcongr
  have he : ‖Z‖ + ‖E‖ ≤ T := by
    refine (add_le_add (norm_add_le _ _) le_rfl).trans (le_trans ?_ (le_max_right _ _))
    rw [norm_smul,Complex.norm_real,norm_neg,Real.norm_eq_abs,add_right_comm]
    exact add_le_add hK (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  simp only [sample,Tilt.mean,tilt_eq η X Q hq]
  exact h n hn U Z E hz hu he

end Boundary

end Kpz.Ballistic
