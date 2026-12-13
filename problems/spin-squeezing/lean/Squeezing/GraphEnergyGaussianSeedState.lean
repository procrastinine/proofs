module

public import Squeezing.VelocityPointerState

@[expose] public section

/-!
# A phase reference with exact Gibbs twirl

If a measurement with operators K acts on a purifying copy, the unnormalized
conditional density on the original sample is R K* K R, where R is the
positive square root of the Gibbs state. Feedback rotates each branch by
the negative angle of the recorded complex number. Completeness then gives
the exact Gibbs expectation of every observable commuting with the charge.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

variable {N : ℕ} {X Y H A R Q : Op N}


variable {ι : Type*} [Fintype ι]

def branch (R Q : Op N) (K : ι → Op N) (z : ι → ℂ) (i : ι) :=
  feedback Q (z i) * (R * star (K i))

def density (R Q : Op N) (K : ι → Op N) (z : ι → ℂ) :=
  ∑ i, branch R Q K z i * star (branch R Q K z i)

theorem positive (R Q : Op N) (K : ι → Op N) (z : ι → ℂ) :
    0 ≤ density R Q K z := Finset.sum_nonneg fun _ _ => gram_nonneg _

theorem dual (hq : Q.toLinearMap.IsSymmetric) (hR : star R = R)
    {K : ι → Op N} (hk : ∑ i, star (K i)*K i = 1) (z : ι → ℂ) (ha : Commute Q A) :
    basisTrace (density R Q K z * A) = basisTrace (R*R*A) := by
  have he (i : ι) : basisTrace (branch R Q K z i * star (branch R Q K z i) * A) =
      basisTrace (R * (star (K i) * K i) * R * A) := by
    rw [branch,star_mul,star_mul,star_star,hR]
    simp only [mul_assoc]
    rw [cyclic]
    simp only [mul_assoc,feedback_fixed hq ha]
  rw [density,Finset.sum_mul,trace_sum]
  simp only [he]
  rw [←trace_sum,←Finset.sum_mul,←Finset.sum_mul,←Finset.mul_sum,hk,mul_one]

theorem normalized (h : H.toLinearMap.IsSymmetric) (hq : Q.toLinearMap.IsSymmetric)
    {K : ι → Op N} (hk : ∑ i, star (K i)*K i = 1) (z : ι → ℂ) (β : ℝ) :
    basisTrace (density (gibbsRoot H β) Q K z) = 1 := by
  have he := dual hq (root_star h) hk z (Commute.one_right _)
    (R:=gibbsRoot H β)
  rw [mul_one,mul_one] at he
  exact he.trans (base_trace h β)

theorem fixed (h : H.toLinearMap.IsSymmetric) (hq : Q.toLinearMap.IsSymmetric)
    {K : ι → Op N} (hk : ∑ i, star (K i)*K i = 1) (z : ι → ℂ) (β : ℝ) (ha : Commute Q A) :
    mean (density (gibbsRoot H β) Q K z) A = gibbs H A β := by
  rw [←base_mean h,mean,dual hq (root_star h) hk z ha]
  rfl

theorem columns (R Q A : Op N) (K : ι → Op N) (z : ι → ℂ)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℂ (Space N)) :
    Ward.prepared (density R Q K z) A ^ 2 =
      ∑ i, ∑ j, ‖A (branch R Q K z i (b j))‖^2 := by
  rw [Ward.prepared_sq (positive _ _ _ _),mean,density,Finset.sum_mul,trace_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht := hs_basis (A:=A * branch R Q K z i) b
  simp only [mul_apply_eq_comp] at ht
  rw [←ht,hs_sq,star_mul]
  simp only [mul_assoc]
  rw [cyclic]
  simp only [mul_assoc]

theorem complete (p : Meter X) (s : Meter Y) (w : ℕ) [NeZero w] :
    ∑ j : Outcome w, star (joint p s j) * joint p s j = 1 := by
  simpa only [mul_one,Pointer.normalized p s] using double_channel p s 1 w


end Squeezing.Velocity.Pointer.Seed
