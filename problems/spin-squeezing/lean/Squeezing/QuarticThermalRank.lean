module

public import Squeezing.QuarticThermalCurved

@[expose] public section

/-!
# Counting high-spin sectors by their top charge levels

After normalizing the raising intensities each nonzero row and column
has sum one. Summation against the distance from the lowest possible
charge bounds the dimension of any invariant subspace by $N+1$ times
its number of top levels. A binomial generating function then bounds the
number of states with almost maximal Casimir.
-/

noncomputable section
namespace Squeezing

open ChainOperators Exchange HybridCasimir HybridQuench HybridGibbs Conjecture Axial GuardHilbert
open scoped InnerProductSpace

namespace Axial.Entries

variable {ι : Type*} [Fintype ι] {E m r : ι → ℝ} (d : Entries E m r)

include d

/-- The ladder may terminate below charge $N/2$. Each top level accounts
for at most $N+1$ basis vectors. -/
theorem top_capacity {n : ℝ} (hm : ∀ i, |m i| ≤ n/2) (g : ι → ℝ)
    (hg : ∀ i, 0 ≤ g i) (ht : ∀ i, r i = 0 → n+1 ≤ g i) :
    (∑ _ : ι, (1:ℝ)) ≤ ∑ i, g i := by
  let P := d.normalize.p
  let f (i : ι) := m i + n/2
  have hstep (i j : ι) : P i j * (f i + 1) = P i j * f j := by
    by_cases h : P i j = 0
    · simp [h]
    · unfold f
      rw [d.normalize.step i j h]
      ring
  have hsum : (∑ i, (∑ j, P i j) * (f i + 1)) =
      ∑ j, (∑ i, P i j) * f j := by
    simp_rw [Finset.sum_mul,hstep]
    exact Finset.sum_comm
  have hpoint (i : ι) :
      1 + (∑ j, P j i) * f i - (∑ j, P i j) * (f i + 1) ≤ g i := by
    have hf : 0 ≤ f i ∧ f i ≤ n := by
      unfold f
      constructor <;> linarith [(abs_le.mp (hm i)).1,(abs_le.mp (hm i)).2]
    have hc : (∑ j, P j i) ≤ 1 := by
      rcases d.normalize.col i with h|⟨h,_⟩
      · exact h.le
      · exact h.le.trans zero_le_one
    have hu : (∑ j, P j i)*f i ≤ f i :=
      (mul_le_mul_of_nonneg_right hc hf.1).trans_eq (one_mul _)
    by_cases h : r i = 0
    · have hn : 0 ≤ (∑ j, P i j) * (f i + 1) :=
        mul_nonneg (Finset.sum_nonneg fun _ _ => d.normalize.nonneg _ _)
          (add_nonneg hf.1 zero_le_one)
      linarith only [ht i h,hu,hf.2,hn]
    · have hr : ∑ j, P i j = 1 := by
        change ∑ j, d.a i j / r i = 1
        rw [←Finset.sum_div,d.row,div_self h]
      rw [hr]
      linarith only [hu,hg i]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,hsum,add_sub_cancel_right] at h
  exact h

end Axial.Entries

namespace QuarticThermal.Levels

variable {N : ℕ} {K L : Op N} (s : Levels K L)

/-- Charge statistics under the full trace can be evaluated in the
computational basis, independently of the two rotational invariants. -/
theorem charge_trace (F : ℝ → ℝ) :
    (∑ i, F (s.m i)) = ∑ x : Config N, F (SpinBath.bathCharge x / 2) := by
  have ht := trace_eq (profile N F)
  rw [LinearMap.trace_eq_sum_inner _ s.B] at ht
  have h := congrArg Complex.re ht
  rw [Complex.re_sum] at h
  have he (i : Fin (2^N)) : expval (profile N F) (s.B i) = F (s.m i) :=
    level_expval _ _ _ (s.B.norm_eq_one i) (profile_eigen F (s.hm i))
  change (basisTrace (profile N F)).re = ∑ i, expval (profile N F) (s.B i) at h
  simp_rw [he] at h
  rw [←h]
  simp [basisTrace,Complex.re_sum]

theorem binomial (t : ℝ) :
    (∑ i, Real.exp (t*(s.m i - (N:ℝ)/2))) = (1 + Real.exp (-t))^N := by
  rw [s.charge_trace (fun u => Real.exp (t*(u - (N:ℝ)/2)))]
  have hp (x : Config N) : Real.exp (t*(SpinBath.bathCharge x / 2 - (N:ℝ)/2)) =
      ∏ i, Real.exp (t*((ThermalQuench.sgn (x i) - 1)/2)) := by
    rw [←Real.exp_sum,←Finset.mul_sum,←Finset.sum_div,Finset.sum_sub_distrib]
    simp only [SpinBath.bathCharge,ThermalQuench.sgn,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,sub_div]
  simp_rw [hp]
  rw [←Fintype.prod_sum (fun (_ : Fin N) (u : Bool) =>
    Real.exp (t*((ThermalQuench.sgn u - 1)/2)))]
  have he : (∑ u : Bool, Real.exp (t*((ThermalQuench.sgn u - 1)/2))) =
      1 + Real.exp (-t) := by
    rw [Fintype.sum_bool]
    norm_num [ThermalQuench.sgn,show (-1 - 1:ℝ)/2 = -1 by norm_num,add_comm]
  rw [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- For an invariant set of basis vectors whose Casimir deficit is at
most $\varepsilon N^2$, a tilted binomial trace controls its size. -/
theorem rank_bound (hN : 0 < N) (p : Fin (2^N) → Prop) [DecidablePred p]
    (hp : ∀ i j, s.d.a i j ≠ 0 → (p j ↔ p i)) {ε : ℝ}
    (hc : ∀ i, p i → (N:ℝ)*(N+2)/4 - expval (HybridCasimir.casimir N) (s.B i) ≤ ε*(N:ℝ)^2)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ i, if p i then (1:ℝ) else 0) ≤
      ((N:ℝ)+1) * Real.exp (2*ε*t*N) * (1+Real.exp (-t))^N := by
  let g (i : Fin (2^N)) :=
    (((N:ℝ)+1) * Real.exp (2*ε*t*N)) * Real.exp (t*(s.m i - (N:ℝ)/2))
  have hg (i : Fin (2^N)) : 0 ≤ g i := by unfold g; positivity
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have htop (i : Subtype p) (hr : s.r i = 0) : (N:ℝ)+1 ≤ g i := by
    have hgap := hc i i.property
    rw [s.casimir,hr] at hgap
    have hcol := s.d.col_nonneg i
    have hm := (abs_le.mp (s.charge_cap i)).2
    have hnear : (N:ℝ)/2 - s.m i ≤ 2*ε*N := by
      apply (mul_le_mul_iff_left₀ hn).mp
      have hz : 0 ≤ ((N:ℝ)/2-s.m i)*(s.m i+1) :=
        mul_nonneg (by linarith only [hm]) (by linarith only [hcol,hr])
      linarith only [hgap,hz]
    unfold g
    rw [mul_assoc,←Real.exp_add]
    apply le_mul_of_one_le_right (by positivity)
    exact Real.one_le_exp_iff.mpr (by linarith only [mul_le_mul_of_nonneg_left hnear ht])
  have hr := (s.d.restrict p hp).top_capacity (fun i => s.charge_cap i)
    (fun i => g i) (fun i => hg i) htop
  have hs (f : Fin (2^N) → ℝ) : (∑ i : Subtype p, f i) = ∑ i, if p i then f i else 0 := by
    rw [←Finset.sum_filter]
    exact (Finset.sum_subtype _ (p := p) (by simp) f).symm
  rw [←hs (fun _ => 1),←s.binomial,Finset.mul_sum]
  apply hr.trans
  rw [hs g]
  apply Finset.sum_le_sum
  intro i _
  split_ifs
  · exact le_rfl
  · exact hg i

theorem rank_exponential (hN : 0 < N) (p : Fin (2^N) → Prop) [DecidablePred p]
    (hp : ∀ i j, s.d.a i j ≠ 0 → (p j ↔ p i)) {ε : ℝ}
    (hc : ∀ i, p i → (N:ℝ)*(N+2)/4 - expval (HybridCasimir.casimir N) (s.B i) ≤ ε*(N:ℝ)^2)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ i, if p i then (1:ℝ) else 0) ≤
      ((N:ℝ)+1) * Real.exp ((2*ε*t+Real.exp (-t))*N) := by
  apply (s.rank_bound hN p hp hc ht).trans
  rw [add_mul (2*ε*t),Real.exp_add,mul_comm (Real.exp (-t)) _,Real.exp_nat_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by positivity)
    ((add_comm _ _).le.trans (Real.add_one_le_exp _)) _

end QuarticThermal.Levels
end Squeezing
