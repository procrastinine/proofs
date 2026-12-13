module

public import Kpz.Profile.WaveSquareDissipation
public import Kpz.Profile.WaveSquareFluctuation
public import Kpz.Profile.WaveSquareCommutator

/-!
# Comparing the Cauchy and Schur equations

Differentiating the mean on vectors identifies the derivative of its
Hilbert--Schmidt difference from the limiting involution. At each time
the exact random equation then gives the two estimates needed to control
the growth of this difference.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace Kpz.Profile.UniformColour.Certificate.Square

open Schur

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {L n T t : ℝ} {X : ℝ → E}

namespace Basis

variable (e : Basis G H) (I : HilbertIdeal E (Op H))

def mean (X : ℝ → E) (s : ℝ) : Op H := e.K s + I.op (X s)

omit [CompleteSpace E] in
private lemma anti (ht : 0 ≤ t) (hm : e.mean I X t * e.J = -(e.J * e.mean I X t)) :
    I.op (X t) * e.J = -(e.J * I.op (X t)) := by
  have h₀ : sign (Op G) * Schur.flip (Op G) = -(Schur.flip (Op G) * sign (Op G)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sign,Schur.flip]
  have hk : e.K t * e.J = -(e.J * e.K t) := by
    rw [e.representation ht,← e.represented_flip ht,← map_mul,← map_mul,h₀,map_neg]
  rw [mean,add_mul,mul_add,hk,neg_add] at hm
  exact add_left_cancel hm

omit [Nontrivial H] [CompleteSpace E] in
private lemma compare_derivatives {V : E} {R : Op H} (ht : 0 ≤ t)
    (hv : HasDerivWithinAt X V (Ici t) t)
    (he : StrongDeriv (e.mean I X) R t) :
    I.op V = R - flow e.Z (e.K t) := by
  ext v
  let p : Op H →L[ℝ] H := (ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ
  have h₁ : HasDerivWithinAt (fun r => I.op (X r) v) (I.op V v) (Ici t) t :=
    (p.comp I.inclusion).hasFDerivAt.comp_hasDerivWithinAt t hv
  have h₂ := ((he v).sub (e.evolution t ht v)).mono (Ici_subset_Ici.mpr ht)
  have h₃ : HasDerivWithinAt (fun r => I.op (X r) v)
      ((R - flow e.Z (e.K t)) v) (Ici t) t := by
    simp only [mean,_root_.add_apply] at h₂
    change HasDerivWithinAt (fun r => e.K r v + I.op (X r) v - e.K r v)
      (R v - flow e.Z (e.K t) v) (Ici t) t at h₂
    simpa using h₂
  exact (h₁.derivWithin (uniqueDiffWithinAt_Ici t)).symm.trans
    (h₃.derivWithin (uniqueDiffWithinAt_Ici t))

/-- At a fixed side length the random operator is its mean plus a
Hilbert--Schmidt fluctuation. The square expectation and the strong
derivative are the finite-colour Cauchy identities along the diagonal. -/
def equation (X : ℝ → E) (L n t : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (m : ℕ) (W : ℂ → Ω → Operator m) (Y : Ω → E),
    m = n ∧ Observation μ W t (e.mean I X t) e.Z ∧ Fluctuation Y μ W t L ∧
    (∃ J, I.op J = bracket (e.mean I X t) e.Z ∧ ShiftKernel J μ W) ∧
    (∫ ω, (e.mean I X t + I.op (Y ω)) * (e.mean I X t + I.op (Y ω)) ∂μ) = 1 ∧
    StrongDeriv (e.mean I X)
      ((∫ ω, flow e.Z (e.mean I X t + I.op (Y ω)) ∂μ) +
        correction (e.mean I X t) e.Z n) t

theorem growth_of_equation {V : E} (ht : 0 ≤ t) (hL : 10^27 ≤ L) (hn : L^9 ≤ n)
    (hv : HasDerivWithinAt X V (Ici t) t)
    (hs : IsSelfAdjoint (e.mean I X t))
    (hm : e.mean I X t * e.J = -(e.J * e.mean I X t))
    (hb : t ≤ L) (hu : ‖e.mean I X t‖ ≤ 2)
    (he : e.equation I X L n t) :
    ⟪X t,V⟫ ≤ ‖X t‖ * (‖X t‖^2+4*forcing L n) := by
  obtain ⟨Ω,mΩ,μ,hμ,m,W,Y,rfl,o,hy',⟨J,hJ,hc⟩,hk,hd⟩ := he
  have hz := (CStarRing.norm_of_mem_unitary e.unitaryZ).le
  have hz' := (CStarRing.norm_of_mem_unitary (Unitary.star_mem e.unitaryZ)).le
  have hy := hy'.centered o hL hn ht hb hu hz
  have hf := I.defect hy _ hk
  obtain ⟨P,hP,hp⟩ := I.pressure hy (e.mean I X t) e.Z hz hz'
  obtain ⟨Q,hQ,hq⟩ := I.correction_bound _ e.Z e.unitaryZ hz hz' hL hn
    ⟨J,hJ,hc.bound o.law hL hn ht hb⟩
  have hr : ‖P+Q‖ ≤ 3*forcing L m := by linarith only [norm_add_le P Q,hp,hq]
  refine e.growth I ht (e.anti I ht hm) hs hf ?_ hr
  rw [e.compare_derivatives I ht hv hd,hP,map_add,hQ]
  unfold mean
  abel

end Basis

/-- Only squares with bounded mean require a fluctuation estimate. -/
structure Moving (e : Basis G H) (I : HilbertIdeal E (Op H))
    (X : ℝ → E) (L n T : ℝ) : Prop where
  initial : X 0 = 0
  continuous : ContinuousOn X (Icc 0 T)
  derivative : ∀ t ∈ Ico 0 T, DifferentiableWithinAt ℝ X (Ici t) t
  self : ∀ t ∈ Ico 0 T, IsSelfAdjoint (e.mean I X t)
  reversal : ∀ t ∈ Ico 0 T, e.mean I X t * e.J = -(e.J * e.mean I X t)
  evolution : ∀ t ∈ Ico 0 T, e.equation I X L n t

theorem Moving.growth {e : Basis G H} {I : HilbertIdeal E (Op H)}
    (h : Moving e I X L n T) (hL : 10^27 ≤ L) (hn : L^9 ≤ n) (hT : T ≤ L) :
    ∀ t ∈ Ico 0 T, ∃ V, HasDerivWithinAt X V (Ici t) t ∧
      (‖X t‖ ≤ 1 → ⟪X t,V⟫ ≤ ‖X t‖ * (‖X t‖^2+4*forcing L n)) := by
  intro t ht
  have hd := (h.derivative t ht).hasDerivWithinAt
  refine ⟨_,hd,fun hx => e.growth_of_equation I ht.1 hL hn hd (h.self t ht)
    (h.reversal t ht) (ht.2.le.trans hT) ?_ (h.evolution t ht)⟩
  apply (norm_add_le _ _).trans
  linarith only [e.bounded t ht.1,I.bound (X t),hx]

end Kpz.Profile.UniformColour.Certificate.Square
