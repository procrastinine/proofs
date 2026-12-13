import Kpz.Profile.ScatterGaugeTimeMarks

/-!
# Uniform loss along the temporal shear

On the retained marks the transformed rapidity grows by at most a
constant factor relative to the width scale. The fifth power of
decay in the time density pays for the quadratic loss of each row.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N M T u x t k s B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {C : Cutoff} {a : Fin (d-1)} {p : Place}
  {e : Fin m → ℝ} {i : Fin m}

lemma shear_rapidity (he : 0 < ε) (hε : ε ≤ 1/128) (hs : |s| ≤ 1)
    (hp : p ∈ core) (hv : p ∈ retained ε) :
    1+|(move (s*ε) p).2| ≤ 4*(1+|p.2|) := by
  have hd := den_pos (s*ε) (core_upper hp)
  have hl := (scale_bound he hs hp (by linarith : ε ≤ 1/32) le_rfl hv).1
  change |ε*p.2| ≤ 1/32 at hv
  rw [abs_mul,abs_of_pos he] at hv
  have h₁ : ε*p.2^2 ≤ |p.2| := by
    rw [←sq_abs,sq,←mul_assoc]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have h₂ : ε*(p.1^2/4) ≤ 1 := by
    refine (mul_le_of_le_one_right he.le ?_).trans (by linarith)
    nlinarith [show 1 ≤ p.1 from hp.1,show p.1 ≤ 2 from hp.2]
  have h₃ : |s*ε*square p| ≤ |p.2| + 1 := by
    rw [mul_assoc,abs_mul,abs_of_nonneg (show 0 ≤ ε*square p by unfold square;positivity)]
    refine (mul_le_of_le_one_left (by unfold square;positivity) hs).trans ?_
    rw [square,mul_add]
    exact add_le_add h₁ h₂
  change 1+|(p.2+s*ε*square p)/den (s*ε) p| ≤ _
  rw [abs_div,abs_of_pos hd,←le_sub_iff_add_le',div_le_iff₀ hd]
  refine (abs_add_le _ _).trans ?_
  nlinarith only [h₃,hl,mul_le_mul_of_nonneg_left hl (abs_nonneg p.2)]

lemma raw_nonneg (k : ℝ) (x : Contact.Mark d) : 0 ≤ rawLoss k x := by
  unfold rawLoss
  positivity

def cap (k : ℝ) (x : Contact.Mark d) := min 2 (rawLoss k x)

lemma cap_measurable (d : ℕ) (k : ℝ) : Measurable (cap (d := d) k) :=
  by
    have h : Measurable (fun x : Contact.Mark d => x.1.1.val) := by fun_prop
    unfold cap rawLoss RectangleModule.halfWidth
    fun_prop

lemma cap_nonneg (k : ℝ) (x : Contact.Mark d) : 0 ≤ cap k x :=
  le_min zero_le_two (raw_nonneg k x)

lemma cap_two (k : ℝ) (x : Contact.Mark d) : |cap k x| ≤ 2 := by
  rw [abs_of_nonneg (cap_nonneg _ _)]
  exact min_le_left _ _

lemma cap_sheared (a : Fin (d-1)) (he : 0 < ε) (hε : ε ≤ 1/128)
    (hs : |s| ≤ 1) (hM : 8 ≤ M) (hd : (d:ℝ) ≤ M)
    (hp : p ∈ core) (hv : p ∈ retained ε) (k : ℝ) :
    cap k (timeMark a M (move (s*ε) p)) ≤ 1152*d*M^4*(1+|p.2|)^2*Dk k^2 := by
  have hz := (moved_bound he hs hp (by linarith : ε ≤ 1/32) le_rfl hv).1
  refine (min_le_right _ _).trans ((time_loss a hz hM hd k).trans ?_)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (shear_rapidity he hε hs hp hv) 2)
    (by positivity : 0 ≤ 72*d*M^4)) (sq_nonneg _)).trans_eq (by ring)

lemma source_moment (C : Cutoff) (d : ℕ) [NeZero d] :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ ε : ℝ,
      IntegrableOn (fun p : Place => |source C d ε p| *(1+|p.2|)^2) upper ∧
      (∫ p in upper, |source C d ε p| *(1+|p.2|)^2) ≤ L := by
  obtain ⟨B,hB,h⟩ := unit_envelope C d
  have hi := (slab_integrable B).integrableOn (s := upper)
  have h₀ : ∀ p, 0 ≤ slabTail B p := fun p =>
    mul_nonneg (indicator_nonneg (fun _ _ => by linarith) _) (tail_pos _).le
  refine ⟨∫ p in upper, slabTail B p,integral_nonneg h₀,fun ε => ?_⟩
  have hm := source_measurable C d ε
  have hb (p : Place) : |source C d ε p| *(1+|p.2|)^2 ≤ slabTail B p := by
    by_cases hn : source C d ε p = 0
    · simpa [hn] using h₀ p
    obtain ⟨hp,hv⟩ := source_supported hn
    rw [source,indicator_of_mem hv,slabTail,indicator_of_mem
      (show p.1 ∈ Icc (1/4:ℝ) 4 from core_zone hp),tail]
    refine (mul_le_mul_of_nonneg_right (h p) (sq_nonneg _)).trans ?_
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ B by linarith) (abs_nonneg p.2)]
  have hg : IntegrableOn (fun p : Place => |source C d ε p| *(1+|p.2|)^2) upper := by
    refine hi.mono' (by fun_prop) (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hb p
  exact ⟨hg,integral_mono hg hi hb⟩

end Kpz.Profile.Gauge.Shear
