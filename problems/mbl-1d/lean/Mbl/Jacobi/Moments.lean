module

public import Mbl.Jacobi.Resolvent
public import Mbl.Jacobi.Paths
public import Mathlib.Tactic.FieldSimp

/-!
# Recovery from second derivatives

Applying a real linear functional L to the two squared resolvent identities
recovers the moments of degrees one and two. At the same time we propagate
the products from the two ends. At neighboring sites the source term gives
the first off-diagonal entry, weighted by the hopping across that edge.
-/

@[expose] public section
noncomputable section

namespace Mbl.Jacobi.Green

variable {n : ℕ} {A : Chain n} {R : Type*} [CommRing R] [Algebra ℝ R]
  (P : Green A R) (L : R →ₗ[ℝ] ℝ)

local notation "ι" => algebraMap ℝ R

/-- The first response matrix. -/
def D (i j : ℕ) := L (P.ε * P.g i j)

/-- The second response matrix, using the square of an individual entry. -/
def Y (i j : ℕ) := L (P.g i j ^ 2)

lemma map_coeff (r : ℝ) (x : R) : L (ι r * x) = r * L x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

private lemma map_coeff_sq (r : ℝ) (x : R) :
    L (ι r ^ 2 * x) = r ^ 2 * L x := by rw [← map_pow, map_coeff]

private lemma map_two (x : R) : L (2 * x) = 2 * L x := by rw [two_mul, map_add, two_mul]

private lemma shift (z : R) (r : ℝ) (x : R) :
    L ((z - ι r) * x) = L (z * x) - r * L x := by
  rw [sub_mul, map_sub, map_coeff]

private lemma shift_sq (z : R) (r : ℝ) (x : R) :
    L ((z - ι r) ^ 2 * x) = L (z ^ 2 * x) - 2 * r * L (z * x) + r ^ 2 * L x := by
  rw [show (z - ι r) ^ 2 * x = z ^ 2 * x - 2 * (ι r * (z * x)) + ι r ^ 2 * x by ring]
  rw [map_add, map_sub, map_two, map_coeff, map_coeff_sq, mul_assoc]

/-- Data needed from an interval that extends one site farther to the left. -/
structure Left (i j : ℕ) (r : ℝ) : Prop where
  u : |L (P.U i j)| ≤ r
  zu : |L (P.z * P.U i j)| ≤ r

/-- Data needed from an interval that extends one site farther to the right. -/
structure Right (i j : ℕ) (r : ℝ) : Prop where
  v : |L (P.V i j)| ≤ r
  zv : |L (P.z * P.V i j)| ≤ r
  w : i + 1 < j → |L (P.W i j)| ≤ r
  x : |L (P.X i j)| ≤ r

/-- The bounds passed from one interval to its subintervals, together
with the two recovered moments and the desired nearest-neighbor entry. -/
structure Recovered (i j : ℕ) (r : ℝ) : Prop extends P.Left L i j r, P.Right L i j r where
  first : |L (P.z * P.g i j ^ 2)| ≤ r
  second : |L (P.z ^ 2 * P.g i j ^ 2)| ≤ r
  edge : j = i + 1 → |A.t i * P.D L i j| ≤ r

variable {i j : ℕ} {M r : ℝ}

private lemma square_estimate_left (hM : Bounded A M) (hr : 0 ≤ r)
    (hY : ∀ a b, |P.Y L a b| ≤ r) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n)
    (hL : P.Left L (i - 1) j r) :
    |L (P.z ^ 2 * P.g i j ^ 2) - 2 * A.v i * L (P.z * P.g i j ^ 2)| ≤ 7 * M ^ 2 * r := by
  have h := congrArg L (P.square_left hi hij hj)
  rw [shift_sq, map_sub, map_add, map_two, shift, map_coeff_sq, map_coeff_sq] at h
  exact square_estimate hM.one hr (hM.diag i hi (by omega)) (hM.edge i (by omega))
    (hM.edge (i - 1) (by omega)) (hY i j) (hY (i + 1) j) (hY (i - 1) j) hL.u hL.zu h

private lemma square_estimate_right (hM : Bounded A M) (hr : 0 ≤ r)
    (hY : ∀ a b, |P.Y L a b| ≤ r) (hij : i < j) (hj : j ≤ n)
    (hR : P.Right L i (j + 1) r) :
    |L (P.z ^ 2 * P.g i j ^ 2) - 2 * A.v j * L (P.z * P.g i j ^ 2)| ≤ 7 * M ^ 2 * r := by
  have h := congrArg L (P.square_right hij hj)
  rw [shift_sq, map_sub, map_add, map_two, shift, map_coeff_sq, map_coeff_sq] at h
  exact square_estimate hM.one hr (hM.diag j (by omega) hj) (hM.edge (j - 1) (by omega))
    (hM.edge j hj) (hY i j) (hY i (j - 1)) (hY i (j + 1)) hR.v hR.zv h

private lemma boundary {z w u : R} {a m : ℝ}
    (hM : 1 ≤ M) (hr : 0 ≤ r) (ha : |a| ≤ M) (hm : |m| ≤ 1)
    (hw : |L w| ≤ r) (hu : |L u| ≤ r) (hu' : |L (z * u)| ≤ r)
    (hp : |m * L (z * w)| ≤ 7 * M ^ 2 * r) (hq : |m * L (z ^ 2 * w)| ≤ 21 * M ^ 3 * r)
    {b : R} (he : b = (z - ι a) * w - u) :
    |m * L b| ≤ 9 * M ^ 2 * r ∧ |m * L (z * b)| ≤ 29 * M ^ 3 * r := by
  have hb : z * b = (z - ι a) * (z * w) - z * u := by rw [he]; ring
  rw [hb, he, map_sub, shift, map_sub, shift, ← mul_assoc z z, ← sq]
  exact boundary_estimate hM hr ha hm hw hu hu' hp hq


/-- One step with a common bound r on the zeroth moments and on the
quantities entering from the next larger intervals. -/
theorem recover_step (hM : Bounded A M) (hr : 0 ≤ r)
    (hY : ∀ a b, |P.Y L a b| ≤ r) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n)
    (hL : P.Left L (i - 1) j r) (hR : P.Right L i (j + 1) r)
    (hm : 0 < gap A.v i j) :
    P.Recovered L i j (stepCost M * r / gap A.v i j) := by
  let m := gap A.v i j
  have h1 : |m| ≤ 1 := by rw [abs_of_pos hm]; exact gap_le_one _ _ _
  have h2 : |m| ≤ |A.v i - A.v j| := by rw [abs_of_pos hm]; exact min_le_right _ _
  have hi' := hM.diag i hi (by omega)
  have hj' := hM.diag j (by omega) hj
  obtain ⟨hp, hq⟩ := recover_moments hM.one hr hi' h1 h2
    (P.square_estimate_left L hM hr hY hi hij hj hL)
    (P.square_estimate_right L hM hr hY hij hj hR)
  obtain ⟨hu, hu'⟩ := boundary L hM.one hr hi' h1 (hY i j) hL.u hL.zu hp hq
    (P.U_step hi hij hj)
  obtain ⟨hv, hv'⟩ := boundary L hM.one hr hj' h1 (hY i j) hR.v hR.zv hp hq
    (P.V_step hij hj)
  have div {a : ℝ} (h : |m * a| ≤ stepCost M * r) :
      |a| ≤ stepCost M * r / m := by
    rw [abs_mul, abs_of_pos hm, mul_comm] at h
    exact (le_div_iff₀ hm).mpr h
  obtain ⟨h9, h29⟩ := subordinate hM.one hr
  have pass {x w : R} (hw : |L w| ≤ r) (he : x = (P.z - ι (A.v j)) * P.U i j - w) :
      |L x| ≤ stepCost M * r / m := by
    apply div
    rw [he, map_sub, shift]
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] using
      edge_estimate hM.one hr hj' (by rw [abs_zero]; linarith [hM.one] : |(0 : ℝ)| ≤ M)
        h1 hw (hY i j) hu hu'
  refine ⟨⟨div (hu.trans h9), div (hu'.trans h29)⟩,
    ⟨div (hv.trans h9), div (hv'.trans h29), fun hl => pass hR.x (P.W_step hl hj),
      pass (hR.w (by omega)) (P.X_step hij hj)⟩, ?_, ?_, ?_⟩
  · have hpos : 0 ≤ M ^ 2 * r := mul_nonneg (sq_nonneg _) hr
    exact div (hp.trans (by linarith))
  · have hpos : 0 ≤ M ^ 3 * r := mul_nonneg (pow_nonneg (zero_le_one.trans hM.one) _) hr
    exact div (hq.trans (by linarith))
  · rintro rfl
    have he := congrArg L (P.edge_step hj)
    rw [map_coeff, map_sub, map_sub, shift, map_coeff_sq] at he
    apply div
    rw [D, he]
    exact edge_estimate hM.one hr hj' (hM.edge i (by omega)) h1 hR.x (hY i (i + 1)) hu hu'

/-- Recovery along nested intervals. Only one denominator is paid at a
visited interval, irrespective of which moments are used at the next step. -/
theorem recover (hM : Bounded A M) {B ω : ℝ} (hB : 0 ≤ B)
    (hY : ∀ a b, |P.Y L a b| ≤ B) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n)
    {k : ℕ} (hk : i + (n - j) ≤ k)
    (hω : 0 < ω) (h : Nested A.v n i j k ω) :
    P.Recovered L i j (stepCost M ^ k * B / ω) := by
  induction k generalizing i j ω with
  | zero => omega
  | succ k ih =>
    obtain ⟨hm, hL, hR⟩ := h.step hω hi hj
    let u := ω / gap A.v i j
    let r := stepCost M ^ k * B / u
    have hu : 0 < u := div_pos hω hm
    have hr : B ≤ r := by
      apply (le_div_iff₀ hu).mpr
      refine (mul_le_of_le_one_right hB hL.le_one).trans ?_
      exact le_mul_of_one_le_left hB (one_le_pow₀ (one_le_stepCost hM.one))
    have hr' := hB.trans hr
    have hl : P.Left L (i - 1) j r := by
      rcases eq_or_lt_of_le hi with he | he
      · rw [← he]
        constructor <;> simp [hr']
      · exact (ih (i := i - 1) (j := j) (by omega) (by omega) hj (by omega) hu hL).toLeft
    have hrgt : P.Right L i (j + 1) r := by
      rcases eq_or_lt_of_le hj with he | he
      · rw [he]
        constructor <;> simp [hr']
      · exact (ih (i := i) (j := j + 1) hi (by omega) he (by omega) hu hR).toRight
    have he : stepCost M * r / gap A.v i j = stepCost M ^ (k + 1) * B / ω := by
      unfold r u
      rw [pow_succ]
      field_simp
    rw [← he]
    exact P.recover_step L hM hr' (fun a b => (hY a b).trans hr) hi hij hj hl hrgt hm

/-- First off-diagonal recovery on every edge using only the global second
response bound and the products of nested field differences. -/
theorem weighted_edge (hM : Bounded A M) {B ω : ℝ} (hB : 0 ≤ B)
    (hY : ∀ a b, |P.Y L a b| ≤ B) (hi : 1 ≤ i) (hin : i + 1 ≤ n)
    (hω : 0 < ω) (h : Nested A.v n i (i + 1) n ω) :
    |A.t i * P.D L i (i + 1)| ≤ stepCost M ^ n * B / ω :=
  (P.recover L hM hB hY hi (by omega) hin (by omega) hω h).edge rfl

end Mbl.Jacobi.Green
