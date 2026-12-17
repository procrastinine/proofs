import Kpz.ThermalDefect.StackComplex

/-!
# Reality of entrance perturbations

This argument applies to any skew-Hermitian displacement, including
a pair made unitary by an arbitrary fixed change of register basis.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}

open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows}

variable {F : ℝ → Term ι d} {H : ℝ → Term κ d}

open Kpz.Profile.Cut.Jet

variable {U : ℂ → Term ι d} {D : ℂ → Term κ d} {w : ℂ}


def Skew (F : ℝ → Mat ι) : Prop := ∀ t, (F t)ᴴ = -F t

theorem source_skew {P : ℝ → Mat ι} (hs : Smooth P) (hp : ∀ t, (P t)ᴴ * P t = 1) :
    Skew (Displacement.source P) := by
  intro t
  have he := iterated_star hs 1 t
  rw [iteratedDeriv_one,iteratedDeriv_one] at he
  have hd := deriv_fun_mul ((smooth_star hs).differentiable (by simp) t)
    (hs.differentiable (by simp) t)
  rw [show (fun x => (P x)ᴴ * P x) = fun _ => 1 from funext hp,deriv_const,he] at hd
  rw [Displacement.source,conjTranspose_neg,conjTranspose_mul,conjTranspose_conjTranspose]
  exact congrArg Neg.neg (eq_neg_of_add_eq_zero_left hd.symm)

omit [NeZero d] in
lemma ProbeGate.real_skew (h : ProbeGate Q U) (x : ℝ) : Skew (field U x) := by
  obtain ⟨_,_,hr⟩ := h.real x
  rw [h.toHolomorphic.agrees hr.unitary]
  exact source_skew hr.smooth hr.unitary

omit [NeZero d] in
lemma Skew.moved (h : Skew F) (Q : RationalSquare V) (m : ℕ) [NeZero m] :
    Skew (Probe.moved Q (0:Fin m) m F) := by
  intro t
  simp only [Probe.moved,Ad,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_auxHom,
    h t,map_neg,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]

omit [DecidableEq ι] in
lemma Skew.jet {f : ℝ → Mat ι} (h : Skew f) (hs : Smooth f) (n : ℕ) :
    (iteratedDeriv n f 0)ᴴ = -(iteratedDeriv n f 0) := by
  rw [← iterated_star hs, show (fun t => (f t)ᴴ) = fun t => -f t from funext h,
    iteratedDeriv_fun_neg]

theorem Skew.response (h : Skew F) (Q : RationalSquare V) (hs : Smooth F)
    (hc : width c ≤ m) :
    (ThermalDefect.response Q m F c)ᴴ = ThermalDefect.response Q m F c := by
  rw [ThermalDefect.response,← encodeRegister_star,conjTranspose_sum]
  refine congrArg (encodeRegister ι d m) (Finset.sum_congr rfl fun i hi => ?_)
  have hn := width_le.mp hc i hi
  have he := (h.moved Q m).jet (Probe.smooth_moved Q hs _ _) i
  rw [moved_eq Q hs (show i < m by omega),← eA2_conjTranspose,← map_neg] at he
  have hh := Probe.first_injective he
  rw [conjTranspose_smul,conjTranspose_smul,star_trivial, Complex.star_def,
    Complex.conj_I, hh, neg_smul, smul_neg Complex.I, neg_neg]

end Kpz.ThermalDefect
