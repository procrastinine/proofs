import Kpz.Profile.WaveSquareWordJets

/-!
# Covariance extracted from a word of length two

At zero each matrix path starts at the identity, so the two separate
second derivatives can be subtracted before division by two. This
recovers the entire covariance rather than only its trace.
-/

noncomputable section

open Matrix Filter MeasureTheory Metric ProbabilityTheory Kpz.Lax Kpz.CurrentBound Kpz.Profile.Scatter
open scoped Topology Matrix.Norms.Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square

namespace AnalyticSample

lemma product_jet {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    deriv f 0 * deriv g 0 =
    (iteratedDeriv 2 (fun z => f z * g z) 0 - iteratedDeriv 2 f 0 * g 0 -
      f 0 * iteratedDeriv 2 g 0)/2 := by
  have he : deriv (fun z => f z * g z) = fun z => deriv f z * g z + f z * deriv g z :=
    funext fun z => ((hf z).hasDerivAt.mul (hg z).hasDerivAt).deriv
  have h := (((hf.deriv 0).hasDerivAt.mul (hg 0).hasDerivAt).add
    ((hf 0).hasDerivAt.mul (hg.deriv 0).hasDerivAt)).deriv
  simp only [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero,he]
  rw [show deriv (fun z => deriv f z * g z + f z * deriv g z) 0 = _ from h]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : ℂ → Ω → ℂ}
  {a b : ℂ}

def twice (f : ℂ → Ω → ℂ) (ω : Ω) := iteratedDeriv 2 (fun z => f z ω) 0

lemma covariance (hf : AnalyticSample μ f 0 1) (hg : AnalyticSample μ g 0 1)
    (hp : AnalyticSample μ (fun z ω => f z ω * g z ω) 0 1)
    (hh : ∀ᵐ ω ∂μ, Differentiable ℂ (fun z => f z ω) ∧ Differentiable ℂ (fun z => g z ω) ∧
      f 0 ω = a ∧ g 0 ω = b) :
    (∫ ω, slopeAt f 0 ω * slopeAt g 0 ω ∂μ) =
      ((∫ ω, twice (fun z ω => f z ω * g z ω) ω ∂μ) - (∫ ω, twice f ω ∂μ) * b -
        a * (∫ ω, twice g ω ∂μ))/2 := by
  have huv := mem_ball_self (x:=(0:ℂ)) zero_lt_one
  have hi : Integrable (twice f) μ := hf.second_integrable huv
  have hj : Integrable (twice g) μ := hg.second_integrable huv
  have hk : Integrable (twice (fun z ω => f z ω * g z ω)) μ := hp.second_integrable huv
  rw [← integral_mul_const,← integral_const_mul,← integral_sub hk (hi.mul_const b),
    ← integral_sub (hk.sub' (hi.mul_const b)) (hj.const_mul a),← integral_div]
  apply integral_congr_ae
  filter_upwards [hh] with ω hω
  simpa only [twice,hω.2.2.1,hω.2.2.2,slopeAt] using product_jet hω.1 hω.2.1

end AnalyticSample

end Kpz.Profile.UniformColour.Certificate.Square

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Disk Square.AnalyticSample

variable {n : ℕ}

def component (i j : Fin n) (z : ℂ) (A : Table n) := A.read false false z i j

def siteEntry (i j : Fin n) (z : ℂ) (P : Plane (Fin n)) := patch P.val (z*Complex.I) i j

lemma raw_one (i j : Fin n) : raw ![i] ![j] = component i j := by
  funext z A
  simp [raw,component]

lemma thin_one (i j : Fin n) : thin ![i] ![j] = siteEntry i j := by
  funext z P
  simp [thin,siteEntry]

lemma raw_two (i j k l : Fin n) :
    raw ![i,k] ![j,l] = fun z A => component i j z A * component k l z A := by
  funext z A
  simp [raw,Fin.prod_univ_two,component]

lemma thin_two (i j k l : Fin n) :
    thin ![i,k] ![j,l] = fun z P => siteEntry i j z P * siteEntry k l z P := by
  funext z P
  simp [thin,Fin.prod_univ_two,siteEntry]

variable [NeZero n]

lemma component_sample (i j : Fin n) : AnalyticSample (unitMeasure n) (component i j) 0 1 :=
  raw_one i j ▸ raw_sample ![i] ![j]

lemma siteEntry_sample (i j : Fin n) : AnalyticSample (lineLaw n) (siteEntry i j) 0 1 :=
  thin_one i j ▸ thin_sample ![i] ![j]

lemma slope_mean (i j : Fin n) : (∫ A, slopeAt (component i j) 0 A ∂unitMeasure n) = 0 := by
  simpa only [raw_one,slopeAt] using first ![i] ![j]

lemma twice_mean (i j : Fin n) : (∫ A, twice (component i j) A ∂unitMeasure n) =
    ((n:ℂ)+1) * (∫ P, twice (siteEntry i j) P ∂lineLaw n) := by
  simpa only [raw_one,thin_one,twice] using second ![i] ![j]

lemma slopes (i j k l : Fin n) :
    (∫ A, slopeAt (component i j) 0 A * slopeAt (component k l) 0 A ∂unitMeasure n) =
    ((n:ℂ)+1) * (∫ P, slopeAt (siteEntry i j) 0 P * slopeAt (siteEntry k l) 0 P ∂lineLaw n) := by
  have ha := raw_sample ![i,k] ![j,l]
  have hb := thin_sample ![i,k] ![j,l]
  have he := second ![i,k] ![j,l]
  rw [raw_two] at ha
  rw [thin_two] at hb
  rw [raw_two,thin_two] at he
  have hu : ∀ᵐ A ∂unitMeasure n, A.Factorization := (square n zero_le_one).factored
  have hs (a b : Fin n) (P : Plane (Fin n)) : Differentiable ℂ (fun z => siteEntry a b z P) :=
    by simpa only [← thin_one,thin_site] using!
      Word.site_regular (fun _ : Fin 1 => false) (fun _ => Complex.I) P ![a] ![b]
  rw [covariance (a:=(1:SquareMatrix n) i j) (b:=(1:SquareMatrix n) k l)
    (component_sample i j) (component_sample k l) ha,
    covariance (a:=(1:SquareMatrix n) i j) (b:=(1:SquareMatrix n) k l)
      (siteEntry_sample i j) (siteEntry_sample k l) hb,twice_mean,twice_mean]
  · unfold twice
    rw [he]
    ring
  · exact .of_forall fun P => ⟨hs i j P,hs k l P,by simp [siteEntry,patch],by simp [siteEntry,patch]⟩
  filter_upwards [hu] with A hA
  exact ⟨hA.entire.entry false false i j,hA.entire.entry false false k l,
    by rw [component,hA.origin],by rw [component,hA.origin]⟩

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
