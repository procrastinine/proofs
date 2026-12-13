module

public import Squeezing.ProductEnergyProbability

@[expose] public section

/-!
# Transferring the probability of a projection

The high likelihood ratios are estimated in the first ensemble and
the complementary terms in the second. Keeping the square root of
the first event probability in the high part gives coefficient one
on the likelihood tail.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open ChainOperators Conjecture GuardHilbert Mixed Ward
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] {p q r L : ι → ℝ}

theorem affinity (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    ∑ i, Real.sqrt (p i)*Real.sqrt (q i) ≤ Real.sqrt (∑ i, p i)*Real.sqrt (∑ i, q i) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg (fun i _ => hp i)),
    Real.sq_sqrt (Finset.sum_nonneg (fun i _ => hq i))]
  simpa only [Real.sq_sqrt (hp _),Real.sq_sqrt (hq _)] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (q i))

theorem event_algebra {x b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : x^2 ≤ b*x+c^2) : x ≤ b+c := by
  by_contra! hx
  have hu := mul_lt_mul_of_pos_right (show c < x-b by linarith only [hx])
    ((add_nonneg hb hc).trans_lt hx)
  nlinarith only [hu,h,mul_le_mul_of_nonneg_right (le_trans
    (le_add_of_nonneg_left hb) hx.le) hc]

theorem probability_bound (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 ≤ r i)
    (hs : ∑ i, p i = 1) (y : ℝ)
    (he : ∀ i, L i ≤ y → q i ≤ Real.exp y * r i)
    (ha : ∑ i, q i ≤ ∑ i, Real.sqrt (p i)*Real.sqrt (q i)) :
    Real.sqrt (∑ i, q i) ≤ Real.sqrt (∑ i, if y < L i then p i else 0) +
      Real.exp (y/4) * Real.sqrt (Real.sqrt (∑ i, r i)) := by
  let f i := if y < L i then p i else 0
  let g i := Real.exp y * r i
  have hf (i) : 0 ≤ f i := by unfold f; split <;> [exact hp i;exact le_rfl]
  have hg (i) : 0 ≤ g i := mul_nonneg (Real.exp_pos _).le (hr i)
  apply event_algebra (Real.sqrt_nonneg _) (by positivity)
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => hq i))]
  apply ha.trans
  calc
    _ ≤ (∑ i, Real.sqrt (f i)*Real.sqrt (q i)) +
        (∑ i, Real.sqrt (p i)*Real.sqrt (g i)) := by
      rw [←Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : y < L i
      · rw [show f i = p i from ite_eq_left hi]
        exact le_add_of_nonneg_right (by positivity)
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (he i (le_of_not_gt hi)))
        (Real.sqrt_nonneg _)).trans (le_add_of_nonneg_left (by positivity))
    _ ≤ _ := by
      apply (add_le_add (affinity hf hq) (affinity hp hg)).trans
      apply le_of_eq
      congr 1
      rw [hs,Real.sqrt_one,one_mul,show ∑ i, g i = Real.exp y * ∑ i, r i from
        (Finset.mul_sum _ _ _).symm,Real.sqrt_mul (Real.exp_pos _).le,
        ←Real.exp_half,mul_pow,Real.sq_sqrt (Real.sqrt_nonneg _),←Real.exp_nat_mul]
      push_cast
      ring_nf

variable {N : ℕ} {η ρ A B P : Op N}

structure Projection (P : Op N) : Prop where
  self : star P = P
  idem : P*P = P

namespace Frame

variable (a : Frame η A) (b : Frame ρ B)

def projected (P : Op N) (z : a.ι × b.ι) :=
  a.p z.1 * ‖⟪b.basis z.2,P (a.basis z.1)⟫_ℂ‖^2

theorem projected_nonneg (P : Op N) (z : a.ι × b.ι) :
    0 ≤ a.projected b P z := mul_nonneg (a.pos _).le (sq_nonneg _)

theorem projected_sum (h : Projection P) :
    ∑ z, a.projected b P z = mean η P := by
  have he := a.rms_eq P
  rw [ProductEnergy.rms_eq a.positive,h.self,h.idem] at he
  rw [he,Fintype.sum_prod_type]
  simp only [projected,←Finset.mul_sum,b.basis.sum_sq_norm_inner_right]

theorem projected_swap (h : Projection P) (z : a.ι × b.ι) :
    ‖⟪b.basis z.2,P (a.basis z.1)⟫_ℂ‖ = ‖⟪a.basis z.1,P (b.basis z.2)⟫_ℂ‖ := by
  have hs : P.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h.self
  have he : ⟪P (b.basis z.2),a.basis z.1⟫_ℂ = ⟪b.basis z.2,P (a.basis z.1)⟫_ℂ := hs _ _
  rw [←he,norm_inner_symm]

theorem projected_reverse (h : Projection P) :
    ∑ z : a.ι × b.ι, b.projected a P z.swap = mean ρ P := by
  rw [←b.projected_sum a h,Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm]
  rfl

theorem projected_low (h : Projection P) (y : ℝ) (z : a.ι × b.ι) (hz : a.logRatio b z ≤ y) :
    a.projected b P z ≤ Real.exp y * b.projected a P z.swap := by
  have hx : a.p z.1 ≤ Real.exp y * b.p z.2 := by
    rw [←a.log_swap b z,←mul_assoc,←Real.exp_add]
    exact le_mul_of_one_le_left (a.pos _).le (Real.one_le_exp (by linarith only [hz]))
  simp only [projected,Prod.fst_swap,Prod.snd_swap,←mul_assoc,a.projected_swap b h z]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

theorem projected_overlap (P : Op N) :
    mean η P ≤ ∑ z, Real.sqrt (a.mass b z)*Real.sqrt (a.projected b P z) := by
  rw [a.diagonal,Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [expval,←b.basis.sum_inner_mul_inner (a.basis i) (P (a.basis i)),Complex.re_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  apply (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _)) (a.pos i).le).trans
  simp only [mass,projected,Real.sqrt_mul (a.pos _).le,Real.sqrt_sq (norm_nonneg _),norm_mul]
  rw [norm_inner_symm (a.basis i),mul_mul_mul_comm (Real.sqrt _),←sq,Real.sq_sqrt (a.pos _).le]

theorem event (h : Projection P) (y : ℝ) :
    Real.sqrt (mean η P) ≤ Real.sqrt (a.tail b y) +
      Real.exp (y/4) * Real.sqrt (Real.sqrt (mean ρ P)) := by
  have he := a.projected_overlap b P
  rw [←a.projected_sum b h] at he
  have hu := probability_bound (a.mass_nonneg b) (a.projected_nonneg b P)
    (r:=fun z => b.projected a P z.swap) (fun z => b.projected_nonneg a P z.swap)
    (a.total b) y (a.projected_low b h y) he
  rw [a.projected_sum b h,a.projected_reverse b h] at hu
  exact hu

end Frame

end Squeezing.ProductEnergy
