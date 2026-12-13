import Kpz.Profile.WaveSegmentLocal
import Kpz.Profile.WaveSegmentWindowed
import Kpz.Profile.WaveSquareJetAverage

/-!
# The cost and first variations in one joint sample
-/

noncomputable section

open MeasureTheory Filter Matrix Real
open scoped ENNReal Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Disk Square.Disk.Table Square.Resampling

namespace Replacement

variable {n : ℕ} [NeZero n] {l L u y r t h : ℝ} {e : Bool}


variable {a b : ℂ} {R : ℝ}

lemma ensemble_law (e : Bool) (hl : 0 ≤ l) (i : Subdivision L l) :
    MeasurePreserving (ensemble e) (drawLaw n (i.r^2) i.u i.y l) (distributionAt n l) := by
  have hm := plug_law (n:=n) e (sq_nonneg i.r) i.left i.right l
  rw [← add_assoc,i.total] at hm
  exact (square_law e hl).1.comp hm

omit [NeZero n] in
def variation (e : Bool) (a b : ℂ) (r : ℝ) (p : Bank n) :=
  observe a b (ensemble e (redo r false p)) - observe a b (ensemble e (redo r true p))

omit [NeZero n] in
def amplitude (e : Bool) (a b : ℂ) (r R : ℝ) (V : Draw n → Table n)
    (o j : Bool) (p : Bank n) :=
  coefficient e a b R (ensemble e (base r p)) (wave e (V (base r p))) (fresh j p) o

lemma sample_energy (e : Bool) (a b : ℂ) (hl : 0 ≤ l) (i : Subdivision L l) :
    price e (record (n:=n) e a b) (i.r^2) i.u i.y l =
      ∫ p, ‖variation e a b i.r p‖^2 ∂commonLaw n i := by
  have hm := (observe_mem (n:=n) hl a b).comp_measurePreserving (square_law e hl).1
  have ht (o : Bool) := hm.comp_measurePreserving
    (sample_law e o (sq_nonneg i.r) i.left i.right i.total)
  exact (energy_pull ((ht false).sub (ht true)) (bank_swap n i.pos i.u i.y l)).symm

lemma sample_mean (n : ℕ) [NeZero n] (hL : 10^27 ≤ L) (hn : L^9 ≤ n)
    (hl : 0 ≤ l) (hl' : l ≤ L) (e : Bool) (a b : ℂ) (ha : |a.im| ≤ thickness L)
    (hb : |b.im| ≤ thickness L) (hi : Integrable (lengthOn (Table.loop 1) b)
      (distributionAt n l))
    (hs : (∫ A, lengthOn (Table.loop 1) b A ∂distributionAt n l) ≤ 10^4 * L * Real.log L)
    (i : Subdivision L l) (V : Draw n → Table n)
    (hv : MeasurePreserving V (drawLaw n (i.r^2) i.u i.y l)
      (timed n (update (fun _ => l) e (i.u+i.r^2)))) :
    ∃ R : ℝ, Real.exp (1/(100*L)) ≤ R ∧ R ≤ 100*L ∧ ∀ o j : Bool,
      let F := fun p => ‖amplitude e a b i.r R V o j p‖^2
      Integrable F (commonLaw n i) ∧
      (∫ p, F p ∂commonLaw n i) ≤ (6*(Real.log L*Variation.scale L n))^2 := by
  have ht := add_nonneg i.left (sq_nonneg i.r)
  have ht' : i.u+i.r^2 ≤ l := by linarith [i.total,i.right]
  obtain ⟨R,hR,hR',h⟩ := lead_mean n hL hn hl hl' ht ht' e a b ha hb hi hs
    (ensemble e) V (ensemble_law e hl i) hv
  refine ⟨R,hR,hR',?_⟩
  intro o j
  have hp : ‖point e a b o‖ ≤ Real.exp (thickness L) := by
    cases o
    · exact spectral_small hL hb e
    exact spectral_small hL ha e
  obtain ⟨ht,hf⟩ := h _ hp
  have hm := bank_link n i.pos i.u i.y l j
  refine ⟨hm.integrable_comp_of_integrable ht,?_⟩
  rw [←hm.map_eq] at hf ht
  rw [integral_map hm.aemeasurable ht.1] at hf
  exact hf

lemma sample_bound (hL : 10^27 ≤ L) (e : Bool) (ha : |a.im| ≤ thickness L)
    (hb : |b.im| ≤ thickness L) (i : Subdivision L l) (V : Draw n → Table n)
    (hv : ∀ᵐ p ∂drawLaw n (i.r^2) i.u i.y l, ∀ z : ℂ, z ≠ 0 →
      remainder e p.2 p.1 (ensemble e p) z = wave e (V p) z)
    (hr : Real.exp (1/(100*L)) ≤ R) (hr' : R ≤ 100*L)
    {M : Bank n → ℝ} (hm : ∀ᵐ p ∂commonLaw n i, admissible e i p (M p)) :
    let F := amplitude e a b i.r R V
    ∀ᵐ p ∂commonLaw n i, ‖variation e a b i.r p‖ ≤
      i.r*(‖F false false p‖+‖F false true p‖+‖F true false p‖+‖F true true p‖) +
      i.r^2*(2*(M p)^23) := by
  have hp := (Real.exp_pos _).trans_le hr
  intro F
  filter_upwards [hm,(bank_base n i.pos i.u i.y l).quasiMeasurePreserving.ae hv] with p h h'
  have hh := (h.2 false).comparison_bound (h.2 true) h.1 hL hr hr' ha hb
  have hc (j o : Bool) : coefficient e a b R (ensemble e (base i.r p))
      (remainder e p.2.2.2 (base i.r p).1 (ensemble e (base i.r p))) (fresh j p) o =
      F o j p := lead_congr hp h' _ _ _
  dsimp only at hh
  rw [hc false false,hc true false,hc false true,hc true true] at hh
  exact hh

end Replacement

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
