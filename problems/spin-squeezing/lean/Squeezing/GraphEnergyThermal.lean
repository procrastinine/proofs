module

public import Squeezing.GraphDynamicsDeficit
public import Squeezing.QuarticThermalRank

@[expose] public section

/-!
# Tracing the cost of a total-spin deficit

Every spin multiplet has an extremal charge and a charge within one
step of zero. We count both using the normalized transition matrix
of the spin ladder. This gives upper and lower bounds on the partition
sum by elementary binomial expressions with one polynomial factor.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Thermal
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture
open scoped InnerProductSpace

open Axial GraphDynamics QuarticThermal CollectiveTraces

theorem central_capacity {ι : Type*} [Fintype ι] {m : ι → ℝ} (s : Steps m)
    {n : ℝ} (hm : ∀ i, |m i| ≤ n/2) (g : ι → ℝ)
    (hg : ∀ i, 0 ≤ g i) (hc : ∀ i, -1 < m i → m i ≤ 0 → n+1 ≤ g i) :
    (∑ _ : ι, (1:ℝ)) ≤ ∑ i, g i := by
  let f (x : ℝ) := if x ≤ 0 then -n/2-x else n/2+1-x
  have ha (i) (h : m i ≤ 0) : f (m i) ≤ 0 := by
    rw [show f (m i) = _ from ite_eq_left h]
    linarith only [(abs_le.mp (hm i)).1]
  have hb (i) (h : 0 ≤ m i) : 0 ≤ f (m i+1) := by
    unfold f
    rw [ite_eq_right (by linarith : ¬ m i+1 ≤ 0)]
    linarith only [(abs_le.mp (hm i)).2]
  have hs := s.transfer (fun i => f (m i)) (fun i => f (m i+1)) ha hb
    (fun i j h => le_of_eq (congrArg f (s.step i j h)))
  have hh (i) : 1 - f (m i) + f (m i+1) ≤ g i := by
    unfold f
    split_ifs with h h' h'
    · linarith only [hg i]
    · linarith only [hc i (by linarith) h]
    · linarith
    linarith only [hg i]
  have he := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hh i
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib] at he
  linarith only [hs,he]

variable {N : ℕ} {t u : ℝ}

abbrev Frame (N : ℕ) := Levels (casimir N) (deficit N)

theorem frame_exists (N : ℕ) : Nonempty (Frame N) :=
  levels (Rotational.total_spin N) (deficit_rotational N)
    (GraphSpin.rotational_commute (deficit_rotational N))

namespace Frame

variable (s : Frame N)

theorem relation (hn : 0 < N) (i : Fin (2^N)) :
    (N:ℝ)*s.b i = (N:ℝ)/2*((N:ℝ)/2+1) -
      (s.r i+s.m i^2+s.m i) := by
  have he := level_expval (deficit N) _ _ (s.B.norm_eq_one i) (s.hb i)
  unfold GraphEnergy.deficit at he
  rw [eval_sub,expval_rsmul,eval_one,expval_rsmul,s.casimir,s.B.norm_eq_one,
    one_pow,mul_one] at he
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  rw [←he]
  field_simp
  ring

theorem top_near (hn : 0 < N) (i : Fin (2^N)) (hr : s.r i = 0) :
    (N:ℝ)/2-s.m i ≤ 2*s.b i := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hm := s.d.col_nonneg i
  have hz : 0 ≤ ((N:ℝ)/2-s.m i)*(s.m i+1) :=
    mul_nonneg (sub_nonneg.mpr (abs_le.mp (s.charge_cap i)).2) (by linarith)
  apply le_of_mul_le_mul_left _ hn'
  linarith only [s.relation hn i,hr,hz]

theorem deficit_near (hn : 0 < N) (i : Fin (2^N)) :
    s.b i ≤ 2*((N:ℝ)/2-s.m i) := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hm := (abs_le.mp (s.charge_cap i)).2
  have hz : 0 ≤ ((N:ℝ)/2-s.m i)*((N:ℝ)+(N:ℝ)/2-s.m i-1) :=
    mul_nonneg (sub_nonneg.mpr hm) (by linarith)
  apply le_of_mul_le_mul_left _ hn'
  linarith only [s.relation hn i,s.d.row_nonneg i,hz]

theorem sectors_le (f g : Fin (2^N) → ℝ)
    (h : ∀ a, (∑ i : {i // s.b i = a}, f i.val) ≤ ∑ i : {i // s.b i = a}, g i.val) :
    ∑ i, f i ≤ ∑ i, g i := by
  rw [←s.sum_sectors f,←s.sum_sectors g]
  exact Finset.sum_le_sum fun a _ => h a

theorem upper_sum (hn : 0 < N) (ht : 0 ≤ t) :
    (∑ i, Real.exp (-t*s.b i)) ≤ ((N:ℝ)+1)*(1+Real.exp (-(t/2)))^N := by
  rw [←s.binomial,Finset.mul_sum]
  apply s.sectors_le
  intro a
  let g := fun i : {i // s.b i = a} =>
    ((N:ℝ)+1)*Real.exp (t*a+t/2*(s.m i - (N:ℝ)/2))
  have hh := (s.sector a).top_capacity (fun i => s.charge_cap i)
    g (fun i => by unfold g; positivity) (fun i hr => by
      unfold g
      apply le_mul_of_one_le_right (by positivity)
      apply Real.one_le_exp_iff.mpr
      have hl := s.top_near hn i hr
      rw [i.property] at hl
      linarith only [mul_le_mul_of_nonneg_left hl ht])
  have he := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-t*a)).le
  rw [Finset.mul_sum,Finset.mul_sum] at he
  apply le_trans (le_of_eq ?_) (le_trans he (le_of_eq ?_))
  · exact Finset.sum_congr rfl fun i _ => by rw [i.property,mul_one]
  apply Finset.sum_congr rfl
  intro i _
  unfold g
  rw [mul_left_comm,←Real.exp_add,show -t*a+(t*a+t/2*(s.m i-N/2)) =
    t/2*(s.m i-N/2) by ring]

theorem central_sum (ht : 0 ≤ u) (t : ℝ) :
    (∑ i, Real.exp (-t*s.b i)) ≤ ((N:ℝ)+1)*Real.exp u*
      ∑ i, Real.exp (-t*s.b i-u*s.m i^2) := by
  rw [Finset.mul_sum]
  apply s.sectors_le
  intro a
  let g := fun i : {i // s.b i = a} => ((N:ℝ)+1)*Real.exp (u-u*s.m i^2)
  have hh := central_capacity (s.sector a).normalize (fun i => s.charge_cap i)
    g (fun i => by unfold g; positivity) (fun i hl hu => by
      unfold g
      apply le_mul_of_one_le_right (by positivity)
      apply Real.one_le_exp_iff.mpr
      change -1 < s.m i at hl
      change s.m i ≤ 0 at hu
      exact sub_nonneg.mpr (mul_le_of_le_one_right ht (by nlinarith)))
  have he := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-t*a)).le
  rw [Finset.mul_sum,Finset.mul_sum] at he
  apply le_trans (le_of_eq ?_) (le_trans he (le_of_eq ?_))
  · exact Finset.sum_congr rfl fun i _ => by rw [i.property,mul_one]
  apply Finset.sum_congr rfl
  intro i _
  unfold g
  rw [i.property,mul_left_comm,←Real.exp_add,mul_assoc,←Real.exp_add]
  congr 2
  ring

theorem lower_sum (hn : 0 < N) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (1+Real.exp (-(2*t)))^N ≤ ((N:ℝ)+1)*Real.exp u*
      ∑ i, Real.exp (-t*s.b i-u*s.m i^2) := by
  rw [←s.binomial]
  refine le_trans (Finset.sum_le_sum (fun i _ => Real.exp_le_exp.mpr ?_))
    (s.central_sum hu t)
  linarith only [mul_le_mul_of_nonneg_left (s.deficit_near hn i) ht]

end Frame

end Squeezing.GraphEnergy.Thermal
