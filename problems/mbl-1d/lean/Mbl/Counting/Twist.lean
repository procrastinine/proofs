module

public import Mbl.Counting.TwistAngles
public import Mbl.Counting.Escape.Angle
public import Mbl.Limits.Dynamics
public import Mathlib.Analysis.InnerProductSpace.MeanErgodic

/-!
# An ergodic spatial shift and transfer at one bond

The time Hilbert space E is the complex trace Hilbert space. K represents
its self-adjoint part, with real inner product. The hypotheses below give
the trace identities for the change in location of the cut and in angle.
Only spatial ergodicity, without a rate, is used in taking averages.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Twist

open Mbl.Limits MeasureTheory Filter Finset
open scoped InnerProductSpace Topology

variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

omit [CompleteSpace E] in
/-- If a vector for angle a is close to an invariant vector for angle b,
its motion at b is uniformly small. -/
theorem motion (U : Dynamics E) (x y : E) (hy : ∀ t, U.U t y = y) (t : ℝ) :
    ‖U.U t x - x‖ ≤ 2 * dist x y := by
  rw [← dist_eq_norm, two_mul]
  apply (dist_triangle (U.U t x) (U.U t y) x).trans
  rw [(U.U t).isometry.dist_eq, hy, dist_comm y x]

/-- The vector v represents the identity. The orbit of left a consists
of the positive products B B* with the half-chain rotation undone.
The vector test h t is the squared modulus of the difference between
the transfer unitary and one. Its norm is bounded by four, even when
the elapsed time is large. -/
structure Translates (U : ℝ → Dynamics E) (x : E) (S : K →L[ℝ] K)
    (v : K) (left : ℝ → K) (B : ℕ → ℝ → E) (test : ℝ → ℝ → K) : Prop where
  contraction : ‖S‖ ≤ 1
  ergodic : ∀ y, (S.eqLocus (1 : K →L[ℝ] K)).starProjection y = ⟪v,y⟫_ℝ • v
  trace : ∀ a, ⟪v,left a⟫_ℝ = (U a).memory x
  fixed : ∀ k a t, (U a).U t (B k a) = B k a
  size : ∀ h t, ‖test h t‖ ≤ 4
  pair : ∀ k a h t, ⟪S^[k] (left a),test h t⟫_ℝ =
    ‖(U (a+h)).U t (B k a) - B k a‖^2

namespace Translates

variable {U : ℝ → Dynamics E} {x : E} {S : K →L[ℝ] K} {v : K}
    {left : ℝ → K} {B : ℕ → ℝ → E} {test : ℝ → ℝ → K}
    (d : Translates U x S v left B test)

include d in
/-- The spatial average converges to a scalar with the squared weight
of the invariant projection at that angle. -/
theorem fill (a : ℝ) :
    Tendsto (fun n : ℕ => birkhoffAverage ℝ S id (n+1) (left a)) atTop
      (𝓝 ((U a).memory x • v)) := by
  have h := S.tendsto_birkhoffAverage_orthogonalProjection d.contraction (left a)
  rw [← Submodule.starProjection_apply, d.ergodic, d.trace] at h
  exact h.comp (tendsto_add_atTop_nat 1)

include d in
/-- Compare the transfer at an angle difference with the first n+1
translates at the two angles. -/
theorem compare (n : ℕ) (a h r : ℝ) (_hr : 0 < r)
    (hb : ∀ k ≤ n, dist (B k (a+h)) (B k a) < r) (t : ℝ) :
    (U a).memory x * ⟪v,test h t⟫_ℝ ≤ 4*r^2 +
      4 * dist (birkhoffAverage ℝ S id (n+1) (left a)) ((U a).memory x • v) := by
  let m := (U a).memory x
  let y := birkhoffAverage ℝ S id (n+1) (left a)
  have h₁ : ⟪y,test h t⟫_ℝ ≤ 4*r^2 := by
    unfold y birkhoffAverage birkhoffSum
    rw [real_inner_smul_left, sum_inner,
      inv_mul_le_iff₀ (show 0 < ((n+1:ℕ):ℝ) by positivity)]
    have hk (k : ℕ) (hkn : k ∈ range (n+1)) :
        ⟪S^[k] (left a),test h t⟫_ℝ ≤ 4*r^2 := by
      rw [d.pair]
      have hn := Nat.le_of_lt_succ (mem_range.mp hkn)
      have hdist := hb k hn
      rw [dist_comm] at hdist
      have hm := motion (U (a+h)) (B k a) (B k (a+h)) (d.fixed k (a+h)) t
      have hm' : ‖(U (a+h)).U t (B k a) - B k a‖ ≤ 2*r := by linarith
      exact (pow_le_pow_left₀ (norm_nonneg _) hm' 2).trans_eq (by ring)
    simpa only [sum_const,card_range,nsmul_eq_mul,id_eq] using sum_le_sum hk
  have h₂ : ⟪m • v - y,test h t⟫_ℝ ≤ 4 * dist y (m • v) := by
    rw [dist_comm,dist_eq_norm,mul_comm]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (d.size h t) (norm_nonneg _))
  rw [inner_sub_left,real_inner_smul_left] at h₂
  change m * _ ≤ _ + 4 * dist y (m • v)
  linarith

variable [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E]
    [MeasurableSpace K] [SecondCountableTopology K] [BorelSpace K]

include d in
/-- Uniform control at zero angle when invariant projections are
nonzero on a set of angles of positive Lebesgue measure. -/
theorem uniform (hl : Measurable left) (hb : ∀ k, Measurable (B k))
    (hp : 0 < volume {a | 0 < (U a).memory x}) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (0:ℝ), ∀ t, ⟪v,test h t⟫_ℝ < ε := by
  have hf : Measurable (fun a => (U a).memory x) := by
    simp_rw [← d.trace]
    exact (continuous_const.inner (𝕜 := ℝ) continuous_id).measurable.comp hl
  let e := fun n a => dist (birkhoffAverage ℝ S id (n+1) (left a)) ((U a).memory x • v)
  have hm (n : ℕ) : Measurable (e n) := by
    have hcont : Continuous (fun y => birkhoffAverage ℝ S id (n+1) y) := by
      unfold birkhoffAverage birkhoffSum
      apply continuous_const.smul
      exact continuous_finsetSum _ fun i _ => S.continuous.iterate _
    exact (hcont.measurable.comp hl).dist (hf.smul measurable_const)
  have ht (a : ℝ) : Tendsto (fun n => e n a) atTop (𝓝 0) := by
    simpa only [dist_self] using (d.fill a).dist
      (tendsto_const_nhds (x := (U a).memory x • v))
  exact continuity (F := fun h t => ⟪v,test h t⟫_ℝ) hb hf hp hm ht d.compare

include d in
/-- A positive set of angles carrying a fixed component suffices to
make all of the real transfer laws uniformly tight. -/
theorem tight {ν : ℝ → Measure ℝ} [∀ t, IsProbabilityMeasure (ν t)]
    (hl : Measurable left) (hb : ∀ k, Measurable (B k))
    (hp : 0 < volume {a | 0 < (U a).memory x})
    (hφ : ∀ h t, ⟪v,test h t⟫_ℝ = 2 * (1 - (charFun (ν t) h).re)) :
    IsTightMeasureSet (Set.range ν) := by
  apply Escape.tight_of_angle
  intro ε hε
  filter_upwards [d.uniform hl hb hp (2*ε) (by positivity)] with h hh
  intro t
  have he := hh t
  rw [hφ] at he
  linarith

end Translates
end Mbl.Counting.Twist
