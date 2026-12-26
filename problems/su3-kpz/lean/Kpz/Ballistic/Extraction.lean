import Kpz.Transport.TimeAverage
import Kpz.Transport.ClockRepresentation

/-!
# Reading the atom linearly from a correlation function

A triangular time average converges to the mass at zero. On the
space where this limit exists it defines a linear functional. We
extend it algebraically to allow polarization before proving any
claims about the limits of mixed correlations. Only its values on
actual autocorrelations will matter.
-/

noncomputable section

open Filter
open scoped Topology

namespace Kpz.Ballistic

open MeasureTheory Kpz.Transport

namespace Extraction

def average (f : ℝ → ℝ) (t : ℝ) := (2 * ∫ s in (0:ℝ)..t, (t-s)*f s) / t^2

lemma add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    average (f + g) = average f + average g := by
  funext t
  simp only [average,Pi.add_apply,mul_add]
  rw [intervalIntegral.integral_add (f:=fun s => (t-s)*f s) (g:=fun s => (t-s)*g s)
    (((continuous_const.sub continuous_id).mul hf).intervalIntegrable _ _)
    (((continuous_const.sub continuous_id).mul hg).intervalIntegrable _ _),mul_add,add_div]

lemma scale (f : ℝ → ℝ) (r : ℝ) : average (r • f) = r • average f := by
  funext t
  simp only [average,Pi.smul_apply,smul_eq_mul,mul_left_comm (t - _) r,
    intervalIntegral.integral_const_mul]
  ring

def domain : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | Continuous f ∧ ∃ l, Tendsto (average f) atTop (𝓝 l)}
  zero_mem' := ⟨continuous_const,0,by
    exact tendsto_const_nhds.congr fun t => by simp [average]⟩
  add_mem' := by
    rintro f g ⟨hf,a,ha⟩ ⟨hg,b,hb⟩
    exact ⟨hf.add hg,a+b,by rw [add hf hg]; exact ha.add hb⟩
  smul_mem' := by
    rintro c f ⟨hf,a,ha⟩
    exact ⟨continuous_const.smul hf,c*a,by rw [scale]; exact ha.const_mul c⟩

lemma limit (f : domain) :
    Tendsto (average f) atTop (𝓝 (limUnder atTop (average f))) := by
  obtain ⟨a,ha⟩ := f.2.2
  rwa [ha.limUnder_eq]

def onDomain : domain →ₗ[ℝ] ℝ where
  toFun f := limUnder atTop (average f)
  map_add' f g := by
    refine Tendsto.limUnder_eq ?_
    change Tendsto (average (f.val + g.val)) _ _
    rw [add f.2.1 g.2.1]
    exact (limit f).add (limit g)
  map_smul' c f := by
    refine Tendsto.limUnder_eq ?_
    change Tendsto (average (c • f.val)) _ _
    rw [scale]
    exact (limit f).const_mul c

def read : (ℝ → ℝ) →ₗ[ℝ] ℝ := onDomain.exists_extend.choose

theorem atom (μ : Measure ℝ) [IsFiniteMeasure μ] :
    read (fun t => (charFun μ t).re) = μ.real {0} := by
  let f := fun t => (charFun μ t).re
  have ht : Tendsto (average f) atTop (𝓝 (μ.real {0})) := by
    refine (ballistic_limit μ).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [integral_kernT_eq_triangular _ _ ht]
    rfl
  let a : domain := ⟨f,Complex.continuous_re.comp continuous_charFun,_,ht⟩
  have he : read.comp domain.subtype = onDomain := onDomain.exists_extend.choose_spec
  exact (DFunLike.congr_fun he a).trans ht.limUnder_eq

end Extraction

end Kpz.Ballistic
