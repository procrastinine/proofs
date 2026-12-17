import Kpz.ModeExclusion.PulseGradient
import Kpz.Experiment.CountingComplex

/-!
# The trace norm of a pulse tested against bounded local observables

We use the closure in the tracial Hilbert space of the local operator
unit ball. Products of spin cuts can then be estimated by the product
of their Hilbert norms, irrespective of their operator norms.
-/
noncomputable section
open Matrix Finset Filter Topology Kpz.Rows Kpz.Setting Kpz.Lax Kpz.ThermalState
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid Kpz.Profile.Cut
open scoped Matrix.Norms.L2Operator InnerProductSpace
namespace Kpz.ModeExclusion.Quantum
variable {d L m : ℕ} [NeZero d] {x y z : Hs d} {K : ℝ}

/-- A uniform operator bound on a vector supplied by local approximants. -/
def Limited (K : ℝ) (x : Hs d) : Prop :=
  x ∈ closure {v : Hs d | ∃ (a : ℤ) (L : ℕ) (X : Obs d L), ‖X‖ ≤ K ∧ emb a L X = v}

lemma Limited.localMatrix {a : ℤ} {X : Obs d L} (hX : ‖X‖ ≤ K) :
    Limited K (emb a L X) := subset_closure ⟨a,L,X,hX,rfl⟩

lemma Limited.norm (hx : Limited K x) : ‖x‖ ≤ K := by
  apply (closure_minimal (t := {v : Hs d | ‖v‖ ≤ K}) ?_
    (isClosed_le continuous_norm continuous_const)) hx
  rintro _ ⟨a,L,X,hX,rfl⟩
  exact (Experiment.norm_emb_le _ _).trans hX

lemma Limited.tendsto {ι : Type*} {f : Filter ι} [f.NeBot] {w : ι → Hs d}
    (hw : Tendsto w f (𝓝 x)) (h : ∀ᶠ i in f, Limited K (w i)) : Limited K x :=
  isClosed_closure.mem_of_tendsto hw h

lemma Limited.extend {F : Hs d → Hs d} (hF : Continuous F)
    (h : ∀ (a : ℤ) (r : ℕ) (X : Obs d r), ‖X‖ ≤ K → Limited K (F (emb a r X)))
    (hx : Limited K x) : Limited K (F x) := by
  refine (closure_minimal ?_ (isClosed_closure.preimage hF)) hx
  rintro _ ⟨a,L,X,hX,rfl⟩
  exact h a L X hX

private lemma triple (a : ℤ) (X Y Z : Obs d L) :
    ‖⟪emb a L Z,emb a L (X*Y)⟫_ℂ‖ ≤ ‖Z‖ * ‖emb a L X‖ * ‖emb a L Y‖ := by
  rw [show ⟪emb a L Z,emb a L (X*Y)⟫_ℂ = ⟪emb a L (Xᴴ * Z),emb a L Y⟫_ℂ by
      rw [inner_emb,inner_emb,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]]
  apply (norm_inner_le_norm _ _).trans
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [norm_emb,norm_emb,←normalizedHS_eq_nrmA,←normalizedHS_eq_nrmA,mul_comm]
  exact (hs_mul_right _ _).trans_eq (by rw [hs_adjoint])

lemma Limited.triple (hz : Limited K z) (a : ℤ) (X Y : Obs d L) :
    ‖⟪z,emb a L (X*Y)⟫_ℂ‖ ≤ K * ‖emb a L X‖ * ‖emb a L Y‖ := by
  refine (closure_minimal (t := {v : Hs d |
    ‖⟪v,emb a L (X*Y)⟫_ℂ‖ ≤ K * ‖emb a L X‖ * ‖emb a L Y‖}) ?_
      (isClosed_le (continuous_id.inner continuous_const).norm continuous_const)) hz
  rintro _ ⟨b,m,Z,hZ,rfl⟩
  let c := min a b
  let j := (a-c).toNat
  let k := (b-c).toNat
  let r := j+L+(k+m)
  have hj : j+L ≤ r := by unfold r;omega
  have hk : k+m ≤ r := by unfold r;omega
  have ha : c+j = a := by unfold j c;omega
  have hb : c+k = b := by unfold k c;omega
  have he := Quantum.triple c (padL d c r j L X) (padL d c r j L Y) (padL d c r k m Z)
  rw [←padL_mul hj,emb_padL hj,emb_padL hj,emb_padL hj,emb_padL hk,ha,hb] at he
  exact he.trans (by gcongr; exact (Experiment.norm_padL_le hk _ _).trans hZ)

abbrev Test (d : ℕ) [NeZero d] := {z : Hs d // Limited 1 z}

abbrev TraceSpace (d : ℕ) [NeZero d] := BoundedContinuousFunction (Test d) ℂ

/-- The tracial pairing with all bounded tests at once. -/
def response (x : Hs d) : TraceSpace d :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => ⟪z.val,x⟫_ℂ,continuous_subtype_val.inner continuous_const⟩
    (‖x‖+‖x‖) fun v w => by
      have h (z : Test d) : ‖⟪z.val,x⟫_ℂ‖ ≤ ‖x‖ :=
        (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
          z.property.norm (norm_nonneg _)).trans_eq (one_mul _))
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add (h v) (h w))

lemma response_apply (x : Hs d) (z : Test d) : response x z = ⟪z.val,x⟫_ℂ := rfl

lemma response_norm (x : Hs d) : ‖response x‖ ≤ ‖x‖ := by
  rw [BoundedContinuousFunction.norm_le (norm_nonneg _)]
  intro z
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
    z.property.norm (norm_nonneg _)).trans_eq (one_mul _))

def observe (d : ℕ) [NeZero d] : Hs d →L[ℂ] TraceSpace d :=
  LinearMap.mkContinuous
    { toFun := response
      map_add' := by intro x y;ext1 z;simp [response_apply]
      map_smul' := by intro c x;ext1 z;simp [response_apply] }
    1 (fun x => by rw [one_mul];exact response_norm _)

lemma observe_apply (x : Hs d) (z : Test d) : observe d x z = ⟪z.val,x⟫_ℂ := rfl

lemma observe_norm (x : Hs d) : ‖observe d x‖ ≤ ‖x‖ := response_norm _

lemma observe_product (a : ℤ) (X Y : Obs d L) :
    ‖observe d (emb a L (X*Y))‖ ≤ ‖emb a L X‖ * ‖emb a L Y‖ := by
  rw [BoundedContinuousFunction.norm_le (by positivity)]
  intro z
  simpa only [observe_apply,one_mul] using z.property.triple a X Y

end Kpz.ModeExclusion.Quantum
