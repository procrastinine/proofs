import Kpz.ThermalPressure.WeakGreen

/-!
# Contact terms from the physical-site pole for every local charge
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open scoped ContDiff
open ThermalHierarchy

variable {F G M X P : Family d} {site : RowIndex d}
variable {D E : (ℝ → ℂ) → ℂ}

open scoped BoundedContinuousFunction
variable {atoms : AtomTable} {edge : ℕ → ℂ → ℂ}

lemma source_strip (h : SourceModel site atoms edge) (i : RowIndex d)
    (z : ℂ) (hz : |z.im| < 1/2) : AnalyticAt ℂ (siteSource site atoms edge i) z := by
  rcases i with ⟨a,n⟩
  rw [siteSource_eq]
  let x := siteLayers site atoms n a
  change AnalyticAt ℂ (fun z => read z x) z
  simp only [read_apply]
  refine Finset.analyticAt_fun_sum _ fun k hk => analyticAt_const.mul ?_
  have hk' : (1:ℝ) ≤ (k:ℝ) := by
    have hb : 1 ≤ k := not_lt.mp fun he =>
      (Finsupp.mem_support_iff.mp hk) (h.data.supports n a k he)
    exact_mod_cast hb
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hz
  exact (phase_regular z ((k:ℝ)/2) (by linarith)).sub (phase_regular z (-((k:ℝ)/2)) (by linarith))


lemma source_inward (site : RowIndex d) (atoms : AtomTable) (edge : ℕ → ℂ → ℂ)
    (a : Jet.Plane d) (n : ℕ) :
    let F := siteSource site atoms edge
    (hor (F-priorWeight*F) + ver (priorWeight*F) : Family d) (a,n) =
      inward (siteLayers site atoms) n a := by
  dsimp only
  funext z
  rw [Pi.add_apply,Pi.add_apply,hor_eq,ver_eq]
  simp only [Pi.sub_apply,Pi.mul_apply,priorWeight,siteSource_eq,inward,
    ThermalState.Fusion.weighted,map_smul,smul_eq_mul,sub_mul,one_mul,view]

lemma weak_of_pairing {f g : ℂ → ℂ} {D : (ℝ → ℂ) → ℂ}
    (hf : ∀ z : ℂ, |z.im| < 1/2 → AnalyticAt ℂ f z)
    (hg : ∀ x : ℝ, AnalyticAt ℂ g x)
    (ht : ∀ ψ : ℝ →ᵇ ℂ, Tendsto (testSum ψ f) (𝓝[<] (1/2:ℝ))
      (𝓝 ((∫ u : ℝ, ψ u * g u) + D ψ))) :
    WeakRim f g D := by
  refine ⟨hf,hg,fun φ hφ hc => ?_⟩
  let ψ : CompactlySupportedContinuousMap ℝ ℂ := ⟨⟨φ,hφ.continuous⟩,hc⟩
  exact ht ψ.toBoundedContinuousFunction

lemma weak_source (h : SourceModel site atoms edge) :
    WeakGreen site (siteSource site atoms edge) (priorWeight * siteSource site atoms edge)
      (fun φ => ((2*π:ℝ):ℂ)*φ 0) := by
  let F := siteSource site atoms edge
  have hf : SmoothAxis F := fun i u => source_strip h i u (by norm_num)
  have hg : SmoothAxis (priorWeight*F) := fun i u => analyticAt_const.mul (hf i u)
  have hh : SmoothAxis (hor (F-priorWeight*F) + ver (priorWeight*F)) := by
    intro i u
    exact (Finset.analyticAt_fun_sum (H i) fun j _ => (hf j u).sub (hg j u)).add
      (Finset.analyticAt_fun_sum (V i) fun j _ => hg j u)
  rintro ⟨a,n⟩
  refine weak_of_pairing (source_strip h _) (hh _) (fun ψ => ?_)
  rw [source_inward site atoms edge a n,ite_apply]
  exact h.shift ψ (a,n)

/-- The polynomial `∑ cⱼ Xʲ`, with `X = -∂ᵤ`, applied to the
Dirac mass, evaluates against derivatives of the test function with positive sign. -/
def contact (c : Flows) (r : ℕ) (φ : ℝ → ℂ) :=
  ∑ j ∈ c.support, (c j : ℂ) * iteratedDeriv (j+r) φ 0

theorem weak_rational (h : SourceModel site atoms edge) (c : Flows) :
    WeakGreen site (rationalSource (siteSource site atoms edge) c)
      (priorWeight * rationalSource (siteSource site atoms edge) c)
      (((2*π:ℝ):ℂ) • contact c 0) := by
  convert (weak_source h).flow c using 1
  funext φ
  simp only [Pi.smul_apply,smul_eq_mul,contact,Nat.add_zero,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end Kpz.ThermalPressure
