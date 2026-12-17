import Kpz.ThermalPressure.Response

/-!
# The first two Taylor coefficients of noncommutative powers
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

structure FirstTwo (f : ℂ → E) (X Y : E) : Prop where
  diff : Differentiable ℂ f
  linear : deriv f 0 = X
  quadratic : deriv (deriv f) 0 = (2:ℂ) • Y

namespace FirstTwo

variable {f g : ℂ → E} {X Y U V : E}

omit [CompleteSpace E] in
lemma const (A : E) : FirstTwo (fun _ => A) 0 0 where
  diff := differentiable_const _
  linear := by simp
  quadratic := by simp

omit [CompleteSpace E] in
lemma line (A B : E) : FirstTwo (fun z => A + z • B) B 0 := by
  have hh (z : ℂ) : HasDerivAt (fun w => A+w • B) B z := by
    simpa using (((hasDerivAt_id' z).smul_const B).const_add A)
  refine ⟨fun z => (hh z).differentiableAt,(hh 0).deriv,?_⟩
  rw [funext fun z => (hh z).deriv]
  simp

lemma add (hf : FirstTwo f X Y) (hg : FirstTwo g U V) : FirstTwo (f+g) (X+U) (Y+V) := by
  have hh (z : ℂ) : deriv (f+g) z = (deriv f + deriv g) z :=
    deriv_add (hf.diff z) (hg.diff z)
  refine ⟨hf.diff.add hg.diff,(hh 0).trans ?_,?_⟩
  · rw [Pi.add_apply,hf.linear,hg.linear]
  · rw [funext hh,deriv_add (hf.diff.deriv _) (hg.diff.deriv _),hf.quadratic,
      hg.quadratic,smul_add]

lemma map (hf : FirstTwo f X Y) (L : E →L[ℂ] F) :
    FirstTwo (fun w => L (f w)) (L X) (L Y) := by
  have hh (z : ℂ) : HasDerivAt (fun w => L (f w)) (L (deriv f z)) z :=
    L.hasFDerivAt.comp_hasDerivAt _ (hf.diff z).hasDerivAt
  refine ⟨fun z => (hh z).differentiableAt,by rw [(hh _).deriv,hf.linear],?_⟩
  rw [funext fun z => (hh z).deriv]
  have he : HasDerivAt (fun w => L (deriv f w)) (L (deriv (deriv f) 0)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt _ (hf.diff.deriv 0).hasDerivAt
  rw [he.deriv,hf.quadratic,map_smul]

lemma sum {ι : Type} {s : Finset ι} {f : ι → ℂ → E} {X Y : ι → E}
    (h : ∀ i ∈ s, FirstTwo (f i) (X i) (Y i)) :
    FirstTwo (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, X i) (∑ i ∈ s, Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun _ j => h _ (Finset.mem_insert_of_mem j))

end FirstTwo
end

section
variable {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {f g : ℂ → R} {X Y U V : R}

lemma FirstTwo.mul (hf : FirstTwo f X Y) (hg : FirstTwo g U V) :
    FirstTwo (fun z => f z * g z) (X * g 0 + f 0 * U) (Y * g 0 + X * U + f 0 * V) := by
  have hh (z : ℂ) : deriv (f*g) z = (deriv f * g + f * deriv g) z :=
    deriv_mul (hf.diff z) (hg.diff z)
  change FirstTwo (f*g) _ _
  refine ⟨hf.diff.mul hg.diff,(hh 0).trans ?_,?_⟩
  · simp only [Pi.add_apply,Pi.mul_apply,hf.linear,hg.linear]
  rw [funext hh,deriv_add ((hf.diff.deriv.mul hg.diff) 0) ((hf.diff.mul hg.diff.deriv) 0),
    deriv_mul (hf.diff.deriv _) (hg.diff _),deriv_mul (hf.diff _) (hg.diff.deriv _),
    hf.quadratic,hg.quadratic,hf.linear,hg.linear]
  simp only [two_smul,add_mul,mul_add]
  abel

def singleWord (H X : R) : ℕ → R
  | 0 => 0
  | n+1 => singleWord H X n * H + H^n * X

def doubleWord (H X Y : R) : ℕ → R
  | 0 => 0
  | n+1 => doubleWord H X Y n * H + singleWord H X n * Y

theorem power (H X : R) (n : ℕ) :
    FirstTwo (fun z : ℂ => (H + z • X)^n) (singleWord H X n) (doubleWord H X X n) := by
  induction n with
  | zero =>
    simp only [pow_zero,singleWord,doubleWord]
    exact FirstTwo.const _
  | succ n h =>
    simpa only [zero_smul,add_zero,mul_zero,pow_succ,singleWord,doubleWord]
      using h.mul (FirstTwo.line H X)

end

end Kpz.ThermalPressure
