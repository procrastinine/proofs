import Kpz.Profile.WaveSquareEndFlags
import Kpz.Profile.WaveSquareSeeds
import Kpz.Profile.WaveUniformLogVariance

/-!
# Integrating the segment estimates over the independent initial flag
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Rotation Square.Disk Square.Disk.Table

variable {n : ℕ} [NeZero n] {T : Bool → ℝ}

variable {m k l r : ℕ} {w : ℝ} {z : ℂ} {P : Lattice n m w}

omit [NeZero n] in
private lemma layer_entries {Ω : Type*} [MeasurableSpace Ω] {U : Ω → Rotation.Group n}
    (h : Measurable U) (hl : l ≤ n) (hr : r ≤ n) :
    Rotation.Coefficients (fun p => layer (U p) hl hr) := by
  have hc := (screen_continuous hr).sub (screen_continuous hl)
  exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (hc.matrix_elem i j).measurable.comp h

omit [NeZero n] in
lemma segment_measurable (z : ℂ) (hl : l ≤ n) (hr : r ≤ n) :
    Measurable (fun p : Edge n × Rotation.Group n => ‖forward (value p.1 z) p.2 hl hr‖) ∧
    Measurable (fun p : Edge n × Rotation.Group n => ‖backward (value p.1 z) p.2 hl hr‖) := by
  have hc : Continuous (fun p : Edge n × Rotation.Group n => value p.1 z) :=
    value_continuous.comp (continuous_fst.prodMk continuous_const)
  have hv := Rotation.Coefficients.continuous hc
  have hf := layer_entries (edgeFlag_measurable (n:=n) false z) hl hr
  have hg := layer_entries (measurable_snd (α := Edge n) (β := Rotation.Group n)) hl hr
  exact ⟨((hf.mul hv).mul hg).norm,((hg.mul hv.inv).mul hf).norm⟩

def EdgeBounds (n : ℕ) [NeZero n] (m : ℕ) (w t : ℝ) : Prop :=
  ∀ {k l r}, RankScale m k w → ∀ z : ℂ, 16*w*t*z.im^2 ≤ n → ∀ U : Rotation.Group n,
    ∀ (hlr : l < r) (hr : r ≤ n), (r:ℝ)-l ≤ 3.01*w →
    Control (axisLaw n t) (16*k) (fun B =>
      ‖(Real.exp (-Rotation.drift n l t z) : ℂ) • forward (value B z) U (hlr.le.trans hr) hr‖)
      (Real.exp 2.3) ∧
    Control (axisLaw n t) (16*k) (fun B =>
      ‖(Real.exp (Rotation.drift n l t z) : ℂ) • backward (value B z) U (hlr.le.trans hr) hr‖)
      (Real.exp 2.3)

theorem seeded_estimates (ht : ∀ b, 0 ≤ T b) (P : Lattice n m w) (e o : Bool)
    (h : EdgeBounds n m w (T e)) (hz : 16*w*T e*z.im^2 ≤ n) (i : Fin m) (s : RankScale m k w) :
    Control (seeded n T) (16*k) (fun p => ‖P.arrive (T e) z (p.1.read e o z) p.2.1 i‖)
      (Real.exp 2.3) ∧
    Control (seeded n T) (16*k) (fun p => ‖P.leave (T e) z (p.1.read e o z) p.2.1 i‖)
      (Real.exp 2.3) := by
  have hn := s.pos
  let F := fun p : Edge n × Rotation.Group n => ‖P.arrive (T e) z (value p.1 z) p.2 i‖
  let G := fun p : Edge n × Rotation.Group n => ‖P.leave (T e) z (value p.1 z) p.2 i‖
  obtain ⟨hu,hv⟩ := segment_measurable z (P.lower i) (P.upper i)
  have hf : Measurable F := by
    simp only [F,Lattice.arrive,norm_smul]
    exact measurable_const.mul hu
  have hg : Measurable G := by
    simp only [G,Lattice.leave,norm_smul]
    exact measurable_const.mul hv
  have he := edge_seed (n:=n) ht e o
  have h' (U : Rotation.Group n) := h s z hz U (P.lt i) (P.upper i) (P.width i)
  have hp : 0 < 16*k := by positivity
  have hF : Control ((axisLaw n (T e)).prod (haar n)) (16*k) F (Real.exp 2.3) :=
    Control.auxiliary hp hf (fun U => (h' U).1)
  have hG : Control ((axisLaw n (T e)).prod (haar n)) (16*k) G (Real.exp 2.3) :=
    Control.auxiliary hp hg (fun U => (h' U).2)
  have hf' := hF.pull he hf
  have hg' := hG.pull he hg
  simp only [F,G,Function.comp_def,Table.edge_value] at hf' hg'
  exact ⟨hf',hg'⟩

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
