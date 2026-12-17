import Kpz.ThermalState.BlockMixture

/-!
# Positive products with a free Gibbs remainder

Keeping finitely many successive blocks fixed and leaving an arbitrary
free right margin gives a density on the whole interval. It is useful
to keep the density itself, since one operator norm then controls all
cancellations in a linear combination of products.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

open Kpz.Rows Kpz.Experiment
variable {m k l : ℕ}

theorem nonneg_ntr_product {P A : Obs d n} (hp : 0 ≤ P) (ha : 0 ≤ A) :
    0 ≤ ntr (P * A) := by
  have hc : (CFC.sqrt P)ᴴ = CFC.sqrt P := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P)
  have ht := trace_nonneg (sandwich_nonneg ha (CFC.sqrt P))
  rw [trace_mul_cycle, hc, CFC.sqrt_mul_sqrt_self P] at ht
  rw [ntr, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; positivity, rfl⟩) ht

theorem pad_nonnegative (h : l+n ≤ m) {P : Obs d n} (hp : 0 ≤ P) :
    0 ≤ padL d 0 m l n P := by
  let Y := CFC.sqrt P
  have hy : Yᴴ = Y := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P)
  have he : Yᴴ * Y = P := by rw [hy]; exact CFC.sqrt_mul_sqrt_self P
  rw [← he, padL_mul h, pad_adjoint h]
  exact star_mul_self_nonneg _

/-- Product of adjacent interval densities, embedded by identities. -/
def tensor (P : Obs d n) (Q : Obs d m) : Obs d (n+m) :=
  padL d 0 (n+m) 0 n P * padL d 0 (n+m) n m Q

theorem prefix_before (P : Obs d n) : Before n (padL d 0 (n+m) 0 n P) :=
  (pad_before _).weaken (by omega)

theorem tensor_nonnegative {P : Obs d n} {Q : Obs d m} (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    0 ≤ tensor P Q :=
  (commute_separate (prefix_before _) (pad_after _)).mul_nonneg
    (pad_nonnegative (by omega) hp) (pad_nonnegative le_rfl hq)

theorem tensor_ntr (P : Obs d n) (Q : Obs d m) : ntr (tensor P Q) = ntr P * ntr Q := by
  rw [tensor, ntr_separate (prefix_before _) (pad_after _), ntr_pad (by omega), ntr_pad le_rfl]

theorem tensor_word (P : Obs d n) (Q : Obs d m) (x : Word d) (l : ℕ) :
    ntr (tensor P Q * word x l (n+m)) =
    ntr (P * word x l n) * ntr (Q * word (skip x (n-l)) (l-n) m) := by
  rw [tensor, word_split x l (rfl : n+m = n+m),
    split_trace (prefix_before _) (pad_after _) (prefix_before _) (pad_after _),
    ← padL_mul (by omega), ← padL_mul le_rfl, ntr_pad (by omega), ntr_pad le_rfl]

variable (η : Bond d) (β : ℝ)

/-- A free Gibbs density in normalized-trace convention. -/
def freeState (m : ℕ) := (normalizer (η.HZ 0 m) β)⁻¹ • weight (η.HZ 0 m) β

theorem freeState_eval (A : Obs d m) :
    ntr (freeState η β m * A) = gibbs (η.HZ 0 m) β A := by
  rw [freeState, ← Complex.coe_smul, Matrix.smul_mul, ntr_smul, Complex.ofReal_inv,
    ← normalizer_gibbs (η.HZ_conjTranspose _ _)]
  exact inv_mul_cancel_left₀
    (Complex.ofReal_ne_zero.mpr (normalizer_pos (η.HZ_conjTranspose _ _) β).ne') _

/-- Total length of a list of prescribed blocks and a free remainder.
As for length probabilities, a list entry of zero means one site. -/
def span : List ℕ → ℕ → ℕ
  | [], m => m
  | j::js, m => j+1 + span js m

theorem le_span (js : List ℕ) (m : ℕ) : m ≤ span js m := by
  induction js with
  | nil => exact le_rfl
  | cons j js ih => rw [span]; omega

/-- The normalized product density associated to the list. -/
def stack : (js : List ℕ) → (m : ℕ) → Obs d (span js m)
  | [], m => freeState η β m
  | j::js, m => tensor (state η β j) (stack js m)

theorem stack_nonnegative (js : List ℕ) (m : ℕ) : 0 ≤ stack η β js m := by
  induction js with
  | nil =>
    exact smul_nonneg (inv_nonneg.mpr (normalizer_pos (η.HZ_conjTranspose _ _) β).le)
      (weight_nonneg (η.HZ_conjTranspose _ _) β)
  | cons j js ih => exact tensor_nonnegative (state_positive _ _ _) ih

theorem stack_normalized (js : List ℕ) (m : ℕ) : ntr (stack η β js m) = 1 := by
  induction js with
  | nil =>
    have h := freeState_eval η β (1 : Obs d m)
    rw [Matrix.mul_one, gibbs_one _ _ (η.HZ_conjTranspose _ _)] at h
    exact h
  | cons j js ih =>
    change ntr (tensor (state η β j) (stack η β js m)) = 1
    rw [tensor_ntr, state_normalized, ih, mul_one]

end Kpz.ThermalState.Block
