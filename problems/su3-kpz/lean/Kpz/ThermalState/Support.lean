import Kpz.ThermalState.Locality
import Kpz.CurrentBound.ColumnCore

/-!
# Support and partial trace in one ambient chain

All intervals act on the same tensor product by tensoring with the
identity. We express support by commuting with matrix units and use the
normalized partial trace to remove sites from the left.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

/-- The full matrix algebra of `n` sites of dimension `d`. -/
abbrev Obs (d n : ℕ) := Matrix (Cfg d n) (Cfg d n) ℂ

/-- The observable acts trivially on the specified sites. -/
def Avoid (P : Fin n → Prop) (X : Obs d n) := ∀ j, P j → (siteMU j).Comm X

/-- Supported in the sites strictly before `p`. -/
abbrev Before (p : ℕ) (X : Obs d n) := Avoid (fun i => p ≤ i.val) X

/-- Supported in the sites beginning at `p`. -/
abbrev After (p : ℕ) (X : Obs d n) := Avoid (fun i => i.val < p) X

namespace Avoid

variable {P Q : Fin n → Prop} {X Y : Obs d n}
omit [NeZero d]

theorem mono (h : Avoid P X) (hp : ∀ i, Q i → P i) : Avoid Q X :=
  fun i hi => h i (hp i hi)

theorem one : Avoid P (1 : Obs d n) := fun i _ => (siteMU i).comm_one

theorem zero : Avoid P (0 : Obs d n) := fun _ _ _ _ => by rw [Matrix.zero_mul, Matrix.mul_zero]

theorem mul (hx : Avoid P X) (hy : Avoid P Y) : Avoid P (X*Y) :=
  fun i hi => (siteMU i).comm_mul (hx i hi) (hy i hi)

theorem sub (hx : Avoid P X) (hy : Avoid P Y) : Avoid P (X-Y) :=
  fun i hi => (siteMU i).comm_sub (hx i hi) (hy i hi)

theorem add (hx : Avoid P X) (hy : Avoid P Y) : Avoid P (X+Y) :=
  fun i hi => (siteMU i).comm_add (hx i hi) (hy i hi)

theorem smul (hx : Avoid P X) (c : ℂ) : Avoid P (c • X) :=
  fun i hi => (siteMU i).comm_smul c (hx i hi)

theorem real (hx : Avoid P X) (c : ℝ) : Avoid P (c • X) := by
  rw [← Complex.coe_smul]
  exact hx.smul _

theorem adjoint (hx : Avoid P X) : Avoid P Xᴴ :=
  fun i hi => Kpz.Rows.Finite.comm_conjTranspose_of (siteMU_star i) (hx i hi)

theorem boltzmann (hx : Avoid P X) (t : ℝ) : Avoid P (weight X t) :=
  fun i hi a b => (commute_weight X t
    (show Commute X ((siteMU i).E a b) from hx i hi a b)).eq

theorem evolved (hx : Avoid P X) (hy : Avoid P Y) (t : ℝ) : Avoid P (imaginary X t Y) :=
  ((hx.boltzmann _).mul hy).mul (hx.boltzmann _)

theorem centered (hx : Avoid P X) (H : Obs d n) (β : ℝ) : Avoid P (ThermalState.centered H β X) :=
  hx.sub (one.smul _)

theorem sum {κ : Type*} (s : Finset κ) (f : κ → Obs d n) (h : ∀ j ∈ s, Avoid P (f j)) :
    Avoid P (∑ j ∈ s, f j) := fun i hi => (siteMU i).comm_sum s fun j hj => h j hj i hi

end Avoid

variable {X Y : Obs d n} {p q : ℕ}

omit [NeZero d] in
theorem Before.weaken (hx : Before p X) (hp : p ≤ q) : Before q X :=
  hx.mono (fun _ hi => hp.trans hi)

omit [NeZero d] in
theorem After.weaken (hx : After p X) (hp : q ≤ p) : After q X :=
  hx.mono (fun _ hi => lt_of_lt_of_le hi hp)

theorem cf_zero_site {i : Fin n} (hx : (siteMU i).Comm X) {v : Fin n → Lt d}
    (hv : v i ≠ 0) : cf v X = 0 := by
  simpa only [(siteMU i).ptr_of_comm hx, ite_eq_right hv] using cf_ptr i v X

/-- Disjoint local algebras commute. -/
theorem commute_separate (hx : Before p X) (hy : After p Y) : Commute X Y := by
  classical
  conv_rhs => rw [← Kpz.Setting.complete Y]
  refine Commute.sum_right _ _ _ fun v _ => ?_
  by_cases hz : cf v Y = 0
  · rw [hz, zero_smul]
    exact Commute.zero_right _
  refine Commute.smul_right ?_ _
  refine comm_tpv (univ.filter (fun i : Fin n => p ≤ i.val))
    (fun i hi => hx i (mem_filter.mp hi).2) (fun i => fL (v i)) ?_
  intro i hi
  simp only [mem_filter, mem_univ, true_and, not_le] at hi
  have he : v i = 0 := by
    by_contra hv
    exact hz (cf_zero_site (hy i hi) hv)
  rw [he, fL_zero]

/-- An observable acting trivially at every site is a scalar. -/
theorem scalar_of_avoid (h : ∀ i : Fin n, (siteMU i).Comm X) : X = ntr X • (1 : Obs d n) := by
  have hc (v : Fin n → Lt d) (hv : v ≠ 0) : cf v X = 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact cf_zero_site (h i) hi
  have hX := (Kpz.Setting.complete X).symm
  rw [Finset.sum_eq_single 0 (fun v _ hv => by rw [hc v hv, zero_smul]) (by simp),
    Fv_zero] at hX
  have hn : ntr X = cf 0 X := by
    conv_lhs => rw [hX]
    rw [ntr, trace_smul, trace_one, smul_eq_mul]
    have hne : (Fintype.card (Cfg d n):ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  rw [hn]
  exact hX

omit [NeZero d] in
theorem before_ptrLeft (hx : Before p X) (q : ℕ) : Before p (ptrLeft X q) := by
  induction q with
  | zero => exact hx
  | succ q ih =>
    intro i hi
    rw [ptrLeft]
    split_ifs with hq
    · by_cases h : i = ⟨q,hq⟩
      · subst i
        exact (siteMU _).comm_ptr _
      · exact (siteMU i).comm_ptr_of_comm _ (siteMU_commutes h) (ih i hi)
    · exact ih i hi

theorem after_ptrLeft (X : Obs d n) (p : ℕ) : After p (ptrLeft X p) :=
  ptrLeft_comm X p

end Kpz.ThermalState
