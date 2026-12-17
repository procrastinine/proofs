import Kpz.ThermalCurrent.VertexRootSpectrum
import Kpz.Yangian.LoweringSpan

/-!
# The joint action on each invariant summand

Working on the image of the first representation lets us reuse
its Cartan and root relations verbatim on a pair. The linear map
used to transport the action is only evaluated on that image.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


namespace Reduction

open scoped ComplexOrder


open PairSpectrum

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {α : Type} [Fintype α] [DecidableEq α] {B : Rep G α}
    {I J F : Type} [Fintype I] [Fintype J] [Fintype F] {R : RootBasis V I J}
    {H : I → Mat α} {E : J → Mat α} {P : PairSpectrum V B F}

def lift (B : Rep G α) (hV : V.cT ≠ 0) : One d →ₗ[ℂ] PairM (Fin d) α :=
  (PowerPair.action V B hV).choose

variable (B : Rep G α) (hV : V.cT ≠ 0)

lemma lift_lc (z : Fin N → ℂ) :
    lift B hV (V.lc z) = joint (V.lc z) (B.lc z) :=
  (PowerPair.action V B hV).choose_spec.1 z

lemma lift_spin (b : Fin N) : lift B hV (V.T b) = generators V B b :=
  (PowerPair.action V B hV).choose_spec.2.1 b

lemma lift_bracket {X Y : One d} (hx : X ∈ lieImage V) (hy : Y ∈ lieImage V) :
    adM (lift B hV X) (lift B hV Y) = lift B hV (adM X Y) :=
  ((PowerPair.action V B hV).choose_spec.2.2 X hx Y hy).symm

lemma lift_adjoint {X : One d} (hx : X ∈ lieImage V) :
    (lift B hV X)ᴴ = lift B hV Xᴴ := by
  obtain ⟨z,rfl⟩ := hx
  rw [lift_lc,V.lc_conjTranspose,lift_lc]
  simp only [joint,conjTranspose_add,conjTranspose_kronecker,Rep.lc_conjTranspose,
    conjTranspose_one]

lemma lift_H (R : RootBasis V I J) (a : I) :
    (lift B hV (R.H a))ᴴ = lift B hV (R.H a) := by
  rw [lift_adjoint B hV (R.cartan a),R.herm]

lemma lift_shift (R : RootBasis V I J) (a : I) (j : J) :
    adM (lift B hV (R.H a)) (lift B hV (R.F j)) = -(R.w a j:ℂ) • lift B hV (R.F j) := by
  rw [lift_bracket B hV (R.cartan a) (R.F_mem j),R.eig_lower,map_smul]

lemma lift_abelian (R : RootBasis V I J) (a b : I) :
    Commute (lift B hV (R.H a)) (lift B hV (R.H b)) := by
  apply sub_eq_zero.mp
  rw [← ad_apply,lift_bracket B hV (R.cartan a) (R.cartan b),R.abelian,map_zero]

variable {B}

lemma lift_inv (P : PairSpectrum V B F) (k : F) {X : One d} (hx : X ∈ lieImage V) :
    Commute (P.P k) (lift B hV X) := by
  obtain ⟨z,rfl⟩ := hx
  rw [lift_lc]
  exact P.joint_inv k ⟨z,rfl,rfl⟩

lemma lift_stable {M : Submodule ℂ (PairM (Fin d) α)}
    (hc : ∀ a, ∀ X ∈ M, lift B hV (R.H a) * X ∈ M)
    (he : ∀ i, ∀ X ∈ M, lift B hV (R.E i) * X ∈ M)
    (hf : ∀ i, ∀ X ∈ M, lift B hV (R.F i) * X ∈ M)
    (hr : ∀ Y, ∀ X ∈ M, X * Y ∈ M) :
    Stable (generators V B) M := by
  refine ⟨fun b X hx => ?_,hr⟩
  have hn : (V.cT:ℂ) ≠ 0 := by exact_mod_cast hV
  have hs := congrArg (lift B hV) (R.spin_expansion b)
  rw [map_smul,lift_spin] at hs
  rw [← inv_smul_smul₀ hn (generators V B b * X),← smul_mul_assoc,hs]
  apply M.smul_mem
  simp only [map_add,map_sum,map_smul,add_mul,Finset.sum_mul,smul_mul_assoc]
  exact M.add_mem (M.sum_mem fun a _ => M.smul_mem _ (hc a X hx))
    (M.sum_mem fun i _ => M.add_mem (M.smul_mem _ (he i X hx)) (M.smul_mem _ (hf i X hx)))

end Reduction
end Kpz.ThermalCurrent
