import Kpz.ThermalCorrected.EdgeKubo
import Kpz.ThermalCorrected.PatternFlux
import Kpz.ThermalCorrected.ChargeSplit
import Kpz.ThermalCorrected.IsotropicWave

/-!
# The bulk formula for the overlap of a corrected spin charge

For a Cartesian family, splitting a charge at a cut leaves a cross
product of the two total spins and the local corrections that straddle
the cut. Rotational invariance converts the first contribution to twice
the spin correlation across the cut.
-/

noncomputable section
open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Experiment
open Kpz.Yangian.Periodic Kpz.Yangian.Thermodynamic

namespace Kpz.ThermalState

open Kpz.ThermalTransport.FiniteRow Kpz.Yangian.Corrected Cartesian
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n : ℕ} [NeZero d] {η : Bond d} {S : Cartesian (One d)}
  {γ : Type} [Fintype γ] [DecidableEq γ]

omit [NeZero d] in
lemma half_spin (q : One d) (k : Fin n) :
    (∑ x ∈ Ico 0 k.val, if h : x < n then loc ⟨x,h⟩ q else 0) = left k q := by
  symm
  refine sum_bij (fun i _ => i.val) (fun i hi => mem_Ico.mpr ⟨by omega,show i < k from mem_Iio.mp hi⟩)
    (fun _ _ _ _ h => Fin.ext h) (fun x hx => ?_) (fun i _ => ?_)
  · have h := (mem_Ico.mp hx).2
    exact ⟨⟨x,by omega⟩,mem_Iio.mpr h,rfl⟩
  · rw [dite_eq_left i.isLt]

omit [NeZero d] in
lemma other_half_spin (q : One d) (k : Fin n) :
    (∑ x ∈ Ico k.val n, if h : x < n then loc ⟨x,h⟩ q else 0) = right k q := by
  symm
  refine sum_bij (fun i _ => i.val) (fun i hi => mem_Ico.mpr ⟨show k ≤ i from mem_Ici.mp hi,i.isLt⟩)
    (fun _ _ _ _ h => Fin.ext h) (fun x hx => ?_) (fun i _ => ?_)
  · obtain ⟨h,h'⟩ := mem_Ico.mp hx
    exact ⟨⟨x,h'⟩,mem_Ici.mpr h,rfl⟩
  · rw [dite_eq_left i.isLt]

omit [NeZero d] in
lemma commute_right_charge {ι : Type} (F : Family ι (Obs d n)) (t : Finset ι) (k : ℕ) :
    Commute (Q F.S 0 k 2) (F.corrected t k n 2) := by
  have h₁ (x : ℕ) (hx : k ≤ x) (a : Fin 3) : Commute (Q F.S 0 k 2) (F.S x a) := by
    rw [Q,Finset.sum_apply]
    exact Commute.sum_left _ _ _ fun i hi =>
      sub_eq_zero.mp (F.separate i x ((mem_Ico.mp hi).2.trans_le hx) 2 a)
  simp only [Family.corrected,Family.Z,one_smul,Pi.add_apply,pairs,Finset.sum_apply]
  refine Commute.add_right (Commute.sum_right _ _ _ fun y hy =>
    Commute.sum_right _ _ _ fun x hx => ?_) (Commute.sum_right _ _ _ fun i hi => ?_)
  · have h₃ := h₁ x (mem_Ico.mp hx).1
    have h₄ := h₁ y (mem_Ico.mp hy).1
    exact ((h₃ 0).mul_right (h₄ 1)).sub_right ((h₃ 1).mul_right (h₄ 0))
  · rw [Q,Finset.sum_apply]
    exact Commute.sum_left _ _ _ fun x hx => Commute.symm (sub_eq_zero.mp
      (F.local_site i x (.inl ((mem_Ico.mp hx).2.trans_le (mem_filter.mp hi).2.1)) 2 2))

omit [NeZero d] in
lemma cross_derivative {X Y : Cartesian (Obs d n)} (hv : Cartesian.Vector X X)
    (hc : ∀ b, Commute (X 2) (Y b)) :
    spinDeriv (X 2) (cross X Y 2) = -(X 0 * Y 0 + X 1 * Y 1) := by
  have h₁ : adM (X 2) (X 0) = Complex.I • X 1 := hv.zx
  have h₂ : adM (X 2) (X 1) = -(Complex.I • X 0) := hv.zy
  change Complex.I • adM (X 2) (X 0 * Y 1 - X 1 * Y 0) = _
  rw [map_sub,ad_mul,ad_mul,h₁,h₂,ad_eq_zero (hc 0).eq,ad_eq_zero (hc 1).eq,
    mul_zero,add_zero,mul_zero,add_zero,neg_mul,smul_mul_assoc,smul_mul_assoc,sub_neg_eq_add,
    smul_add,smul_smul,smul_smul,Complex.I_mul_I,neg_one_smul,neg_one_smul]
  abel

theorem crossing_component (hη : Isotropic η S) (β : ℝ) (k : Fin n) (a : Fin 3) :
    gibbs (η.HZ 0 n) β (left k (S a) * right k (S a)) =
      gibbs (η.HZ 0 n) β (left k (S 2) * right k (S 2)) := by


  rw [left,left,right,right,Finset.sum_mul,Finset.sum_mul,gibbs_sum,gibbs_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum,gibbs_sum,gibbs_sum]
  refine sum_congr rfl fun j _ => ?_
  have h := hη.mixed_table i j β 0 a a
  rw [ite_eq_left rfl,mixed,mixed,Kpz.Singlet.evo_zero_time,Kpz.Singlet.evo_zero_time] at h
  exact h


/-- Local terms whose support meets both sides of the cut. -/
def crossingCorrection (P : Pattern S γ) (k : Fin n) : Obs d n :=
  let F := P.family n
  ∑ i ∈ (F.active (P.inside n) 0 n).filter (fun i => F.lo i < k.val ∧ k.val < F.hi i), F.z i 2

lemma cut_derivative (P : Pattern S γ) (k : Fin n) :
    spinDeriv (left k (S 2)) (P.charge n) =
      -(left k (S 0) * right k (S 0) + left k (S 1) * right k (S 1)) +
      spinDeriv (left k (S 2)) (crossingCorrection P k) := by
  let F := P.family n
  let t := P.inside n
  have hl (a : Fin 3) : Q F.S 0 k.val a = left k (S a) :=
    (congrFun (Pattern.sum_spin S n 0 k.val) a).trans (half_spin _ _)
  have hr (a : Fin 3) : Q F.S k.val n a = right k (S a) :=
    (congrFun (Pattern.sum_spin S n k.val n) a).trans (other_half_spin _ _)
  have he := congrFun (corrected_split (F:=F) t (Nat.zero_le k.val) k.isLt.le) 2
  rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,Finset.sum_apply] at he
  have h₁ : Commute (Q F.S 0 k.val 2) (F.corrected t 0 k.val 2) :=
    sub_eq_zero.mp (F.corrected_vector t (Nat.zero_le k.val)).zz
  have h₂ := h₁.add_right (commute_right_charge F t k.val)
  have add (A B Z : Obs d n) : spinDeriv A (B+Z) = spinDeriv A B + spinDeriv A Z := by
    rw [spinDeriv,spinDeriv,spinDeriv,Matrix.mul_add,Matrix.add_mul,← smul_add]
    congr 1
    abel
  change spinDeriv _ (F.corrected t 0 n 2) = _
  rw [he,← hl,add,Pattern.derivation_zero h₂,zero_add,add,
    cross_derivative (F.total_cartesian (Nat.zero_le k.val)) (spins_apart F 2),hl,hl,hr,hr,hl]
  rfl

theorem crossing_formula (hη : Isotropic η S) (P : Pattern S γ) (β : ℝ) (k : Fin n) :
    gibbs (η.HZ 0 n) β (spinDeriv (left k (S 2)) (P.charge n)) =
      -(2 * gibbs (η.HZ 0 n) β (left k (S 2) * right k (S 2))) +
        gibbs (η.HZ 0 n) β (spinDeriv (left k (S 2)) (crossingCorrection P k)) := by
  rw [cut_derivative,gibbs_add,gibbs_neg,gibbs_add,crossing_component hη β k 0,
    crossing_component hη β k 1,two_mul]

/-- The overlap is a limit of equal-time correlations with the
only short-range contribution coming from the straddling corrections. -/
theorem corrected_bulk (hη : Isotropic η S) {P : Pattern S γ} {f : Completion S}
    {κ : ℝ} {m r : ℕ} (hB : P.Boundary η f κ m) (hw : ∀ c, (P.tagged κ).width c ≤ r)
    (β : ℝ) :
    Tendsto (fun i =>
      -(2 * gibbs (η.HZ 0 (2*i+1)) β (left (centralCut i) (S 2) * right (centralCut i) (S 2))) +
        gibbs (η.HZ 0 (2*i+1)) β (spinDeriv (left (centralCut i) (S 2))
          (crossingCorrection (P.tagged κ) (centralCut i))))
      atTop (𝓝 ((β:ℂ)*(P.coupling f κ η β:ℂ))) := by
  have he := hB.flux hη hw
  exact (corrected_static (hη.herm 2) (hη.basis_zero 2 β) (hη.conserves 2)
    he.first he.last he.flux).congr fun i => crossing_formula hη _ _ _


end Kpz.ThermalState
