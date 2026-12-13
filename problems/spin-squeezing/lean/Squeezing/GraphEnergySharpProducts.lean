module

public import Squeezing.GraphEnergySharpWindow
public import Squeezing.GraphEnergySharpPenalty

@[expose] public section

/-!
# Simultaneous integer records

For commuting spin components the record is a product of cosine windows.
Its disturbance is bounded by the sum of the individual disturbances,
while its Gaussian normalization is the product of the individual ones.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {s : ι → Finset ℤ} {x y : ι → ℝ}

abbrev Outcomes (s : ι → Finset ℤ) := ∀ i, ↥(s i)

def amplitude (n : Outcomes s) (x : ι → ℝ) := ∏ i, window (n i) (x i)

theorem factor (s : ι → Finset ℤ) (f : ι → ℤ → ℝ) :
    ∑ n : Outcomes s, ∏ i, f i (n i) = ∏ i, ∑ n ∈ s i, f i n := by
  rw [←Fintype.prod_sum (fun i (n : s i) => f i n)]
  exact Finset.prod_congr rfl fun i _ =>
    (Finset.sum_subtype (s i) (fun _ => Iff.rfl) (f i)).symm

theorem amplitude_unit (hx : ∀ i, grid (x i) ⊆ s i) :
    ∑ n : Outcomes s, amplitude n x ^ 2 = 1 := by
  simp only [amplitude,←Finset.prod_pow]
  rw [factor s (fun i n => window n (x i)^2)]
  simp only [window_partition (hx _),Finset.prod_const_one]

theorem coordinate_factor (hx : ∀ i, grid (x i) ⊆ s i) (a : ι) (f : ℤ → ℝ) :
    ∑ n : Outcomes s, amplitude n x ^ 2 * f (n a) =
      ∑ n ∈ s a, window n (x a)^2 * f n := by
  let g (i : ι) (n : ℤ) := window n (x i)^2 * (if i=a then f n else 1)
  have h (n : Outcomes s) : amplitude n x ^ 2 * f (n a) = ∏ i, g i (n i) := by
    simp only [g,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true,
      amplitude,Finset.prod_pow]
  simp_rw [h]
  rw [factor,Finset.prod_eq_single a]
  · simp only [g,ite_true]
  · intro i _ hi
    simp only [g,ite_eq_right hi,mul_one,window_partition (hx _)]
  simp

theorem amplitude_error (hx : ∀ i, grid (x i) ⊆ s i) (a : ι) :
    ∑ n : Outcomes s, amplitude n x ^ 2 * (x a-(n a).val)^2 ≤ 1 := by
  rw [coordinate_factor hx a (fun n => (x a-(n:ℝ))^2)]
  exact window_error (hx a)

theorem scalar_overlap {s : Finset ℤ} {x y : ℝ} (hx : grid x ⊆ s) (hy : grid y ⊆ s) :
    |∑ n ∈ s, window n x * window n y| ≤ 1 := by
  have hp := Finset.sum_nonneg (s:=s) fun n _ => sq_nonneg (window n x+window n y)
  have hm := Finset.sum_nonneg (s:=s) fun n _ => sq_nonneg (window n x-window n y)
  simp only [add_sq,sub_sq,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.mul_sum,window_partition hx,window_partition hy] at hp hm
  exact abs_le.mpr ⟨by linarith only [hp],by linarith only [hm]⟩

omit [Fintype ι] in
theorem overlap_sum (f : ι → ℝ) (h : ∀ i, |f i| ≤ 1) (t : Finset ι) :
    |(∏ i ∈ t, f i)-1| ≤ ∑ i ∈ t, |f i-1| := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,
      show f i*(∏ j ∈ t, f j)-1 = (f i-1)+f i*((∏ j ∈ t, f j)-1) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (le_refl _) ((mul_le_of_le_one_left (abs_nonneg _) (h _)).trans ih)

theorem amplitude_overlap (hx : ∀ i, grid (x i) ⊆ s i) (hy : ∀ i, grid (y i) ⊆ s i) :
    |(∑ n : Outcomes s, amplitude n x * amplitude n y)-1| ≤
      8*(∑ i, (x i-y i)^2) := by
  simp only [amplitude,←Finset.prod_mul_distrib]
  rw [factor s (fun i n => window n (x i) * window n (y i)),Finset.mul_sum]
  exact (overlap_sum _ (fun i => scalar_overlap (hx i) (hy i)) _).trans
    (Finset.sum_le_sum fun i _ => window_overlap (hx i) (hy i))

omit [Fintype ι] [DecidableEq ι] in
theorem normalizer (s : Finset ℤ) {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) :
    ∑ n ∈ s, Real.exp (-a*(n:ℝ)^2) ≤ Real.exp (2+Real.log 4-Real.log a/2) := by
  let l := Real.sqrt a
  have hl : 0 < l := Real.sqrt_pos.mpr ha
  have hl' : l ≤ 1 := Real.sqrt_le_one.mpr hu
  have hs : l^2 = a := Real.sq_sqrt ha.le
  have hh (n : ℤ) : Real.exp (-a*(n:ℝ)^2) ≤ Real.exp 2 * (Real.exp (-l))^(n-0).natAbs := by
    rw [sub_zero,←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp,←hs]
    have hd : (n.natAbs:ℝ) = |(n:ℝ)| := by
      have he := congrArg (fun z : ℤ => (z:ℝ)) (Int.natCast_natAbs n)
      simpa only [Int.cast_natCast,Int.cast_abs] using he
    rw [hd,←sq_abs (n:ℝ)]
    linarith only [sq_nonneg (l*|(n:ℝ)| - 1/2)]
  refine (Finset.sum_le_sum fun n _ => hh n).trans ?_
  rw [←Finset.mul_sum,←Real.log_sqrt ha.le,add_sub_assoc,Real.exp_add 2 (_-_),
    Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<4),Real.exp_log hl]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact (geometric s 0 (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))).trans (geometric_cost hl hl')

def recordPrice (a : ι → ℝ) := ∑ i, (2+Real.log 4-Real.log (a i)/2)

def recordPenalty (a : ι → ℝ) (n : Outcomes s) := ∑ i, a i * ((n i).val:ℝ)^2

theorem simultaneous_cost (s : ι → Finset ℤ) (q : ℝ) {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hu : ∀ i, a i ≤ 1) :
    ∑ n : Outcomes s, Real.exp (q-recordPenalty a n) ≤ Real.exp (q+recordPrice a) := by
  simp only [sub_eq_add_neg,recordPenalty,←Finset.sum_neg_distrib,←neg_mul,Real.exp_add,
    Real.exp_sum,←Finset.mul_sum]
  rw [factor s (fun i n => Real.exp (-a i*(n:ℝ)^2)),recordPrice,Real.exp_sum]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ =>
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (fun i _ =>
      normalizer _ (ha i) (hu i))) (Real.exp_pos _).le

end Squeezing.GraphEnergy.Sharp
