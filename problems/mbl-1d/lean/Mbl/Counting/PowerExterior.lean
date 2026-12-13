module

public import Mbl.Counting.PowerShort
public import Mbl.Memory.Barrier

/-!
# Orthogonality when adding sites to a box

Operators on the old sites form a closed algebra. Averaging the old
evolution therefore keeps its support, including after differentiation
in the phase. If each added interaction contains a traceless factor
outside the old box, its cross term with every old observable vanishes.
This preserves the full coefficient one on both old costs.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Power

open Matrix Finset MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

open Mbl.Memory.Ising Mbl.Memory.ProductSystem Mbl.LateTime

variable {I : Type*} {σ : I → Type*} [DecidableEq I] [Fintype I]
    [∀ i, DecidableEq (σ i)] [∀ i, Fintype (σ i)] {S T : Finset I}
    {H M D A B : Op σ}

omit [DecidableEq I] [∀ i, Fintype (σ i)] in
private lemma local_one (S : Finset I) : OnSites S (1 : Op σ) := by
  simpa [realDiag] using
    (onSites_diagonal (σ := σ) (S := S) (D := fun _ => 1) fun _ _ _ => rfl)

private def localAlgebra (σ : I → Type*) [∀ i, DecidableEq (σ i)] [∀ i, Fintype (σ i)]
    (S : Finset I) : Subalgebra ℂ (Op σ) where
  carrier := {X | OnSites S X}
  zero_mem' := onSites_zero _
  one_mem' := local_one _
  mul_mem' := fun h k => OnSites.mul h k
  add_mem' := fun h k => OnSites.add h k
  algebraMap_mem' z := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (local_one _).smul _

/-- A rotation generated on S acts only on S. -/
theorem local_phase (h : OnSites S M) (a : ℝ) : OnSites S (propagator M a) := by
  let : NormedAlgebra ℚ (Op σ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hc : IsClosed ((localAlgebra σ S : Set (Op σ))) :=
    (localAlgebra σ S).toSubmodule.isClosed_of_finiteDimensional
  refine NormedSpace.exp_mem (R := ℂ) hc ?_
  change OnSites S (a • (Complex.I • M))
  rw [← Complex.coe_smul]
  exact (h.smul _).smul _

/-- Averaging local observables preserves support, even for a family
which is not Hermitian. -/
theorem local_mean {f : ℝ → Op σ} (hc : Continuous f)
    (hf : ∀ a, OnSites S (f a)) (u : ℝ) : OnSites S (mean f u) where
  support x y he := by
    by_contra hn
    have ha (a : ℝ) : f a x y = 0 :=
      by_contra fun h => hn ((hf a).support x y h)
    apply he
    rw [← mean_entry hc]
    simp [ha,mean]
  fixed g hg x y := by
    rw [← mean_entry hc,← mean_entry hc]
    exact congrArg (fun p : ℝ → ℂ => mean p u) (funext fun a => (hf a).fixed g hg x y)

theorem local_average (hh : H.IsHermitian) (hH : OnSites S H) (hA : OnSites S A)
    (u : ℝ) : OnSites S (average H u A) :=
  local_mean (orbit_continuous hh A)
    (fun t => ((local_phase hH t).mul hA).mul (local_phase hH t).adjoint) u

theorem local_corrected (hh : H.IsHermitian) (hH : OnSites S H)
    (hM : OnSites S M) (u a : ℝ) : OnSites S (corrected H M u a) :=
  (local_average hh hH (local_phase hM _) _).mul (local_phase hM _)

theorem local_slope (hh : H.IsHermitian) (hH : OnSites S H)
    (hM : OnSites S M) (u a : ℝ) : OnSites S (slope H M u a) :=
  (local_average hh hH (hM.mul (local_phase hM _)) _).smul _

variable [Nonempty (Config σ)]

/-- The added observable has zero partial trace over the exterior.
The scalar bound accounts for both its external and crossing terms. -/
structure Exterior (S : Finset I) (D : Op σ) (C : ℝ) : Prop where
  centered : ∀ X, OnSites S X → tau (D*X) = 0
  decomposition : ∃ (T : Finset I) (W : Op σ), Disjoint T S ∧ OnSites T W ∧
    2*(hsSq W + ‖D-W‖^2) ≤ C

/-- A sum of terms with one traceless exterior factor is centered
against the old local algebra. No uniform site dimension is needed. -/
theorem centered_sum {ι : Type*} (s : Finset ι) {f : ι → Op σ}
    (hf : ∀ i ∈ s, ∃ (T R : Finset I) (X Y : Op σ), f i = X*Y ∧
       OnSites T X ∧ OnSites R Y ∧ Disjoint T R ∧ Disjoint T S ∧ tau X = 0)
    (ha : OnSites S A) : tau ((∑ i ∈ s, f i)*A) = 0 := by
  rw [Matrix.sum_mul,tau,trace_sum,Finset.sum_div]
  refine sum_eq_zero fun i hi => ?_
  obtain ⟨T,R,X,Y,hx,hT,hR,htr,hts,h₀⟩ := hf i hi
  have hy : OnSites (R ∪ S) (Y*A) :=
    (hR.mono subset_union_left).mul (ha.mono subset_union_right)
  change tau (f i * A) = 0
  rw [hx,mul_assoc,factor hT hy (disjoint_union_right.mpr ⟨htr,hts⟩),h₀,zero_mul]

lemma disjoint_square (ha : OnSites T A) (hb : OnSites S B) (ht : Disjoint T S) :
    hsSq (A*B) = hsSq A * hsSq B := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,← density_trace,← density_trace,← density_trace,
    star_mul,mul_assoc A B,← mul_assoc B,tau_cycle A,
    mul_assoc (B*star B),factor (hb.mul hb.adjoint) (ha.adjoint.mul ha) ht.symm,
    tau_cycle (star A),mul_comm]

variable {C : ℝ}

theorem Exterior.square (hd : Exterior S D C) (hb : OnSites S B) :
    hsSq (D*B) ≤ C*hsSq B := by
  obtain ⟨T,W,ht,hw,hc⟩ := hd.decomposition
  have hh := hsSq_sub_le (W*B) ((W-D)*B)
  rw [sub_mul,sub_sub_cancel,disjoint_square hw hb ht,← sub_mul] at hh
  have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_hsSq_mul (W-D) B) 2
  rw [Real.sq_sqrt (hsSq_nonneg _),mul_pow,Real.sq_sqrt (hsSq_nonneg _),norm_sub_rev] at he
  linarith only [hh,he,mul_le_mul_of_nonneg_right hc (hsSq_nonneg B)]

/-- No loss on the old squared norm. The new contribution costs only
an exterior second moment times the squared norm of the old weight B. -/
theorem Exterior.enlarge (hd : Exterior S D C) (ha : OnSites S A) (hb : OnSites S B) :
    hsSq (A+D*B) ≤ hsSq A + C*hsSq B := by
  have hx : tracePair A (D*B) = 0 := by
    have hz : tau (star A*(D*B)) = 0 := by
      rw [tau_cycle, mul_assoc,hd.centered _ (hb.mul ha.adjoint)]
    have ht := congrArg Complex.re hz
    rwa [tau,← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.zero_re] at ht
  have h₁ := Mbl.Sun.sub_pair A (D*B)
  rw [hx] at h₁
  linarith only [h₁,hsSq_parallelogram A (D*B),hd.square hb]

end Mbl.Counting.Power
