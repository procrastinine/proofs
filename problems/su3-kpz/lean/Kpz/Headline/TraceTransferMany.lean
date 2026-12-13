import Kpz.Headline.TraceDisplaced
import Kpz.Headline.TraceDisplacedRaw
import Kpz.Headline.TraceQuartet
import Kpz.Headline.TraceMeasured

/-!
# Transferring several windows to one lattice

The comparison bounds the integral of one minus the real part
of a product. Each factor can have its own sign, width and centre.
The weight of the lattice integral includes the inverse square of
the discrete derivative and the spatial scale.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate NNReal ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge Kpz.LaxFamily Angular.RankOne

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [Nonempty X] {D : Cut Ω} {d : ℕ} [NeZero d] [NeZero (d-1)]
  {Q q : Matrix (Fin d) (Fin d) ℂ}
  {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {u : SignedLaw X}
  {A P T : Ω → ℝ} {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {J : JointRows hS q Q κ}


namespace Comparison

open Kpz.Profile.Cut.JointRows


open Correlation Kpz.Transport

variable {G : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {e K L N : ℝ} {C : Cutoff}
  {f a : Ω → ℂ} {g b : ℝ × Y → ℂ}

structure Estimate (D : Cut Ω) (κ : Kernel ℝ Y) (N e : ℝ)
    (f : Ω → ℂ) (g : ℝ × Y → ℂ) : Prop where
  left : Integrable (loss f) D.ν
  right : Integrable (deviation g) (brillouin ⊗ₘ κ)
  error : |total D.ν f - expense κ N g| ≤ e^2

def Ranged (X : Type*) [MeasurableSpace X] [Nonempty X]
    (G : Ω → Fin (d-1) → ℝ × ℝ → ℂ) (J : JointRows hS q Q κ)
    (N K : ℝ) (f : Ω → ℂ) (g : ℝ × Y → ℂ) : Prop :=
  Measurable g ∧ ∃ R, 1 ≤ R ∧ R ≤ K ∧ Dual X G J f (pull N g) N (1/96) R

omit [IsMarkovKernel κ] [NeZero (d-1)] in
lemma Ranged.both (ha : Ranged X G J N K f g) (hb : Ranged X G J N L a b) :
    Ranged (Bool × X) G J N (K+L) (f*a) (g*b) := by
  obtain ⟨hg,R,hr,hr',hu⟩ := ha
  obtain ⟨hb,R',hs,hs',hv⟩ := hb
  exact ⟨hg.mul hb,R+R',by linarith,add_le_add hr' hs',hu.both hv⟩

omit [IsMarkovKernel κ] [NeZero (d-1)] in
lemma Ranged.double (ha : Ranged X G J N K f g) :
    Ranged (Bool × X) G J N (K+K) f g := by
  have h : Ranged X G J N K 1 1 := by
    obtain ⟨_,R,hr,hR,hu⟩ := ha
    exact ⟨measurable_const,R,hr,hR,hu.blank⟩
  simpa only [mul_one] using ha.both h

omit [NeZero (d-1)] in
lemma Ranged.estimate [SFinite D.ν] (ha : Ranged X G J N K f g)
    (hi : Isometry D G Q) (hd : 10^250 ≤ d) (he : 0 < e) (he' : e ≤ 1)
    (hn : (2*d/e)^80000 ≤ N) (hK : K ≤ (d:ℝ)^16/e^12) :
    Estimate D κ N e f g := by
  obtain ⟨hg,R,hr,hR,hu⟩ := ha
  have hs := scale hd he he' hn
  have hn' := zero_lt_one.trans_le hs
  have hm := (hu.matched hi hr (test_scale hs) (budget hd J.hermitian (probe_trace J))).mono
    (list_bound hd he he' hn hr (hR.trans hK))
  have hi' : Measurable (loss g) := measurable_const.sub (Complex.continuous_re.measurable.comp hg)
  have hv : Integrable (deviation g) (brillouin ⊗ₘ κ) := by
    have hw : Integrable (fun y => deviation g y/N^2) (brillouin ⊗ₘ κ) :=
      (chart_integrable κ hn' hi').mp hm.right
    exact (hw.mul_const (N^2)).congr (.of_forall fun y =>
      div_mul_cancel₀ (deviation g y) (pow_ne_zero 2 hn'.ne'))
  refine ⟨hm.left,hv,?_⟩
  rw [← (pull_cost hn' hg hv).2]
  exact hm.error

namespace Slice

def classical (s : Slice e) (C : Cutoff) (G : Ω → Fin (d-1) → ℝ × ℝ → ℂ) :=
  signal C (shiftedField G s.b) s.ε s.x s.t

def quantum (s : Slice e) (J : JointRows hS q Q κ) (hb : UniformBounds C d ((d:ℝ)^14))
    (N : ℝ) := displacedMean J hb s.positive N s.x s.t s.b

variable (s : Slice e) (J : JointRows hS q Q κ) (hf : Version D F G)
  (hc : Regular C d) (hd : 10^250 ≤ d) (he : 0 < e) (hn : (2*d/e)^80000 ≤ N)

omit [IsMarkovKernel κ] in
include hf he hn in
lemma ranged :
    Ranged (Cell.Mark d) G J N (((d:ℝ)^16/e^12)/4) (s.classical C G)
      (s.quantum J (uniform_bound (large hd) hc) N) := by
  have w := s.window hd he hn hc
  have hr := s.separated hd he hn
  have hl : 2 ≤ 2/s.ε := by rw [le_div_iff₀ s.positive]; linarith [s.upper]
  have hh : 2/s.ε ≤ N^(1/96:ℝ) := (div_le_div_of_nonneg_right
    (by norm_num : (2:ℝ) ≤ 4) s.positive.le).trans hr
  obtain ⟨hm,hu⟩ := displaced_dual J hf w (hl.trans hh) le_rfl hh s.shift s.x s.t
  exact ⟨hm,s.size d,s.lower_size hd,s.upper_size hd he,hu⟩


variable [SFinite D.ν] (hi : Isometry D G Q)
include hf he hn hi

lemma single :
    Estimate D κ N e (s.classical C G) (s.quantum J (uniform_bound (large hd) hc) N) :=
  (s.ranged J hf hc hd he hn).estimate hi hd he (by linarith [s.lower,s.upper]) hn
    (by linarith [count hd he (by linarith [s.lower,s.upper])])

lemma pair (u : Slice e) :
    let M := fun v : Slice e => v.quantum J (uniform_bound (large hd) hc) N
    Estimate D κ N e (s.classical C G * u.classical C G) (M s * M u) := by
  have he' : e ≤ 1 := by linarith [s.lower,s.upper]
  exact ((s.ranged J hf hc hd he hn).both (u.ranged J hf hc hd he hn)).estimate
    hi hd he he' hn (by linarith [count hd he he'])

lemma triple (u v : Slice e) :
    let M := fun l : Slice e => l.quantum J (uniform_bound (large hd) hc) N
    Estimate D κ N e (s.classical C G * u.classical C G * v.classical C G)
      (M s * M u * M v) := by
  have hu := (s.ranged J hf hc hd he hn).both (u.ranged J hf hc hd he hn)
  exact (hu.both (v.ranged J hf hc hd he hn).double).estimate
    hi hd he (by linarith [s.lower,s.upper]) hn (le_of_eq (by ring))

lemma four (u v w : Slice e) :
    let M := fun l : Slice e => l.quantum J (uniform_bound (large hd) hc) N
    let Z := fun l : Slice e => l.classical C G
    Estimate D κ N e (Z s * Z u * (Z v * Z w)) (M s * M u * (M v * M w)) := by
  have hu := (s.ranged J hf hc hd he hn).both (u.ranged J hf hc hd he hn)
  have hv := (v.ranged J hf hc hd he hn).both (w.ranged J hf hc hd he hn)
  exact (hu.both hv).estimate hi hd he (by linarith [s.lower,s.upper]) hn (le_of_eq (by ring))

end Slice
end Comparison
end Kpz.Headline.Static
