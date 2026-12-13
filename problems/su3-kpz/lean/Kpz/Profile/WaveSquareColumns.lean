module

public import Kpz.Profile.WaveSquareCircle
public import Kpz.Profile.WaveSquareIdeal

/-!
# Operators with square-summable columns

Use the Fourier basis of the circle to represent a Hilbert–Schmidt
operator by the sequence of its columns. Cauchy–Schwarz bounds its
operator norm by the Hilbert norm of that sequence.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal lp

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Schur

abbrev Columns := ℓ²(ℤ,Space)

theorem ext_basis {A B : Op Space} (h : ∀ i, A (basis i) = B (basis i)) : A = B := by
  apply ContinuousLinearMap.ext
  intro x
  have ha := A.hasSum (basis.hasSum_repr x)
  have hb := B.hasSum (basis.hasSum_repr x)
  simp only [map_smul,h] at ha hb
  exact ha.unique hb

namespace Columns

variable (X Y : Columns) (x : Space)

lemma sum_norm : HasSum (fun i => ‖X i‖^2) (‖X‖^2) := by
  simpa using lp.hasSum_norm (p:=2) (by simp) X

private lemma cauchy :
    Summable (fun i => ‖basis.repr x i‖ * ‖X i‖) ∧
      ∑' i, ‖basis.repr x i‖ * ‖X i‖ ≤ ‖X‖ * ‖x‖ := by
  have hp : (2:ℝ≥0∞).toReal.HolderConjugate (2:ℝ≥0∞).toReal := by
    rw [Real.holderConjugate_iff]
    norm_num
  obtain ⟨C,_,hc,hs⟩ := Real.inner_le_Lp_mul_Lq_hasSum_of_nonneg hp
    (norm_nonneg (basis.repr x)) (norm_nonneg X)
    (fun i => norm_nonneg (basis.repr x i)) (fun i => norm_nonneg (X i))
    (lp.hasSum_norm hp.pos (basis.repr x)) (lp.hasSum_norm hp.symm.pos X)
  refine ⟨hs.summable,hs.tsum_eq.trans_le ?_⟩
  rwa [mul_comm,← basis.repr.norm_map x]

lemma summable : Summable (fun i => basis.repr x i • X i) := by
  apply Summable.of_norm
  simpa only [norm_smul] using (cauchy X x).1

def linear : Space →ₗ[ℂ] Space where
  toFun x := ∑' i, basis.repr x i • X i
  map_add' x y := by
    simp only [map_add,lp.coeFn_add,Pi.add_apply,add_smul]
    exact (summable X x).tsum_add (summable X y)
  map_smul' c x := by
    simp only [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply]
    exact Summable.tsum_const_smul c (summable X x)

lemma estimate : ‖linear X x‖ ≤ ‖X‖ * ‖x‖ := by
  change ‖∑' i, basis.repr x i • X i‖ ≤ _
  have hh : Summable (fun i => ‖basis.repr x i • X i‖) := by
    simpa only [norm_smul] using (cauchy X x).1
  apply (norm_tsum_le_tsum_norm hh).trans
  simpa only [norm_smul] using (cauchy X x).2

def op : Op Space := (linear X).mkContinuous ‖X‖ (estimate X)

lemma op_basis (i : ℤ) : op X (basis i) = X i := by
  change ∑' j, basis.repr (basis i) j • X j = X i
  rw [basis.repr_self,tsum_eq_single i]
  · simp
  intro j hj
  simp [lp.single_apply,hj]

lemma bound : ‖op X‖ ≤ ‖X‖ := (op X).opNorm_le_bound (norm_nonneg X) (estimate X)

lemma faithful : Function.Injective op := by
  intro X Y h
  apply lp.ext
  funext i
  rw [← op_basis X,← op_basis Y,h]

def inclusion : Columns →L[ℂ] Op Space := by
  let A : Columns →ₗ[ℂ] Op Space :=
    { toFun := op
      map_add' := fun X Y => ext_basis fun i => by
        rw [add_apply,op_basis,op_basis,op_basis]; rfl
      map_smul' := fun c X => ext_basis fun i => by
        rw [smul_apply,op_basis,op_basis]; rfl }
  exact A.mkContinuous 1 fun X => by rw [one_mul]; exact bound X

lemma inclusion_apply : inclusion X = op X := rfl

end Columns

end Kpz.Profile.UniformColour.Certificate.Square.Circle
