module

public import Squeezing.GraphEnergyGaussianBalanceAdaptiveBinary
public import Squeezing.GraphEnergyGaussianBalanceVariation

@[expose] public section

/-!
# Trace distance on the spin commutant

Each charge defines a subnormalized state on the algebra commuting
with the charge and raising operator. The dual trace norm compares
this state with the original restriction multiplied by the Gaussian
probability of that charge. A separate binary measurement can realize
any test contraction for each term of the sum.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open GibbsSymmetry RotationSpectrum.Radius

variable {N : ℕ} {w : Magnet N} {β a D : ℝ}
open Finset
variable {m : ℝ}
variable {X Y T : Op N}
variable {ι : Type} [Fintype ι] {f : w.Frame}


structure Probe (w : Magnet N) where
  op : Op N
  symm : op.toLinearMap.IsSymmetric
  bound : ‖op‖ ≤ 1
  charge : Commute w.Q op
  raise : Commute w.A op

instance (w : Magnet N) : Nonempty (Probe w) :=
  ⟨⟨0,by simp,by simp,
    Commute.zero_right _,Commute.zero_right _⟩⟩

def restricted (f : w.Frame) (β : ℝ) (i : ℕ) (z : ℝ) (p : Probe w) :=
  |gibbs w.H (p.op*slice f (site N i)) β - gibbs w.H p.op β * z|

def discrepancy (f : w.Frame) (β a : ℝ) (i : ℕ) :=
  restricted f β i (probability N (β*a) i)

def commutantDistance (f : w.Frame) (β a : ℝ) (i : ℕ) :=
  sSup (Set.range (discrepancy f β a i))

theorem weighted_sup {α : Type} [Nonempty α]
    (S : Finset ℕ) (F : ℕ → α → ℝ) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    {B : ℝ} (h : ∀ t : ℕ → α, ∑ i ∈ S, r i*F i (t i) ≤ B) :
    ∑ i ∈ S, r i*sSup (Set.range (F i)) ≤ B := by
  induction S using Finset.induction_on generalizing B with
  | empty => simpa only [sum_empty] using h (fun _ => Classical.arbitrary α)
  | @insert i S hi ih =>
    rw [sum_insert hi,add_comm,←le_sub_iff_add_le',mul_comm,←le_div_iff₀ (hr i)]
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨v,rfl⟩
    rw [le_div_iff₀ (hr i),le_sub_iff_add_le',←le_sub_iff_add_le]
    apply ih
    intro t
    have hh := h (Function.update t i v)
    rw [sum_insert hi,Function.update_self] at hh
    have ht (j) (hj : j ∈ S) : Function.update t i v j = t j :=
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    rw [←sum_congr (s₁:=S) (f:=fun j => r j*F j (Function.update t i v j))
      (g:=fun j => r j*F j (t j)) rfl (fun j hj => by rw [ht j hj])]
    linarith only [hh]

theorem restricted_le (p : Probe w) {s : Resolution w Bool}
    (he : s.op true * s.op true - s.op false * s.op false = p.op)
    (f : w.Frame) (β : ℝ) (i : ℕ) (z : ℝ) :
    restricted f β i z p ≤
      ∑ l, |s.law f β l i-s.weight β l*z| := by
  rw [restricted,←he,sub_mul,gibbs_sub,gibbs_sub,Fintype.sum_bool]
  apply le_trans _ (abs_sub _ _)
  unfold Resolution.law Resolution.weight
  exact le_of_eq (congrArg abs (by ring))

theorem commutant_bound (hf : Lattice f) (hn : 0 < N) (ht : 0 < β*a)
    {d : ℝ} (hd : ∀ s : ℕ → Resolution w Bool, adaptiveDistance s f β a ≤ d) :
    ∑ i ∈ range (N+1), (1+coordinate N i^2)*commutantDistance f β a i ≤
      variationCost d (1+momentBound (β*a) 1) := by
  apply weighted_sup _ (discrepancy f β a) (fun i => 1+coordinate N i^2)
    (fun _ => by positivity)
  intro p
  choose s hs using fun i => binary_resolution (p i).symm (p i).bound (p i).charge (p i).raise
  apply le_trans _ (adaptive_variation s hf hn ht (hd s))
  exact sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (restricted_le (p i) (hs i) f β i _) (by positivity)



theorem restricted_bdd (hf : Lattice f) (β : ℝ) (i : ℕ) (z : ℝ) :
    BddAbove (Set.range (restricted f β i z)) := by
  refine ⟨mass f β (site N i) + |z|,?_⟩
  rintro _ ⟨p,rfl⟩
  obtain ⟨s,hs⟩ := binary_resolution p.symm p.bound p.charge p.raise
  apply (restricted_le p hs f β i z).trans
  have he (l) : |s.law f β l i - s.weight β l*z| ≤
      s.law f β l i + s.weight β l*|z| := by
    apply (abs_sub _ _).trans_eq
    rw [abs_mul,s.law_eq,s.weight_eq hf,abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (sq_nonneg _)]
  apply (sum_le_sum (s:=univ) fun l _ => he l).trans_eq
  rw [sum_add_distrib,←sum_mul,s.sum_weight hf,s.sum_charge,one_mul]

theorem commutant_nonneg (f : w.Frame) (β a : ℝ) (i : ℕ) :
    0 ≤ commutantDistance f β a i :=
  Real.sSup_nonneg (by rintro _ ⟨p,rfl⟩; exact abs_nonneg _)

theorem test_le (hf : Lattice f) (β a : ℝ) (i : ℕ) (p : Probe w) :
    discrepancy f β a i p ≤ commutantDistance f β a i :=
  le_csSup (restricted_bdd hf β i _) ⟨p,rfl⟩

end Squeezing.GraphEnergy.Gaussian.Balance
