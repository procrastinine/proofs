module

public import Kpz.Profile.WaveSquareCurve
public import Kpz.Profile.WaveSquareExhaust

/-!
# Comparing the finite expectation with the circle solution

The finite problem specifies the matrix loop, its mean and its centred
angular kernel. Its three fixed operators are the sign, the shift and
the reversal on Laurent modes. The limiting problem is used only to
choose the moving comparison and its Hilbert--Schmidt coordinates.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Schur

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def deterministic (B : Op Space) (c : ℝ → Kernels) (t : ℝ) :=
  B + ideal.op (Kernels.lift (c t))

variable {n : ℕ} {L T t : ℝ} {B Z J : Op Space} {c : ℝ → Kernels}
  {g m : ℝ → ℂ × ℂ → ℂ}

def Slice (B Z : Op Space) (n : ℕ) (L T t : ℝ) (c : ℝ → Kernels)
    (g : ℂ × ℂ → ℂ) : Prop :=
  let K := deterministic B c
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (W : ℂ → Ω → Operator n),
    Law μ W t ∧
    (∀ a b : ℂ, a ≠ 0 → b ≠ 0 → g (a,b) = kernelMean μ W (a,b)) ∧
    (t < T →
      (∀ z : ℂ, ∀ᵐ ω ∂μ, (W (spectral 1 z) ω)⁻¹ * W (spectral 1 z) ω = 1) ∧
      (∀ z : ℂ, ∀ᵐ ω ∂μ, (W (spectral 1 (-conj z)) ω)⁻¹ = star (W (spectral 1 z) ω)) ∧
      (∀ z, AEStronglyMeasurable (lengthOn W z) μ) ∧
      ∃ Y : Ω → Columns, Fluctuation Y μ W t L ∧
        (∫ ω, (K t + ideal.op (Y ω)) * (K t + ideal.op (Y ω)) ∂μ) = 1 ∧
        StrongDeriv K
          ((∫ ω, flow Z (K t + ideal.op (Y ω)) ∂μ) + correction (K t) Z n) t)

structure Process (B Z J : Op Space) (n : ℕ) (L T : ℝ) (c : ℝ → Kernels)
    (g : ℝ → ℂ × ℂ → ℂ) : Prop where
  initial : Kernels.lift (c 0) = 0
  analytic : ∀ t ∈ Icc 0 T, DifferentiableOn ℂ (g t) nonzero
  formula : ∀ t ∈ Icc 0 T, ∀ x y, (mode 1 y - mode 1 x) * c t (x,y) =
    2 * mode 1 y * (g t (mode 1 x,mode 1 y) - 1)
  continuous : ContinuousOn (fun r => Kernels.lift (c r)) (Icc 0 T)
  derivative : ∀ t ∈ Ico 0 T,
    DifferentiableWithinAt ℝ (fun r => Kernels.lift (c r)) (Ici t) t
  self : ∀ t ∈ Ico 0 T, IsSelfAdjoint (deterministic B c t)
  reversal : ∀ t ∈ Ico 0 T, deterministic B c t * J = -(J * deterministic B c t)
  slice : ∀ t ∈ Icc 0 T, Slice B Z n L T t c (g t)

theorem Process.realized (p : Process B Z J n L T c g) (ht : 0 ≤ T) :
    Realized n T (g T) := by
  obtain ⟨Ω,mΩ,μ,hμ,W,hw,hg,-⟩ := p.slice T ⟨ht,le_rfl⟩
  exact ⟨Ω,mΩ,μ,hμ,W,hw,hg⟩

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {e : Basis G Space} (h : Representation e m)

def deviation (c : ℝ → Kernels) (t : ℝ) := Kernels.lift (c t) - h.path t

lemma Representation.mean (c : ℝ → Kernels) (ht : 0 ≤ t) :
    e.mean ideal (deviation h c) t = deterministic (e.K 0) c t := by
  rw [Basis.mean,deviation,map_sub,h.op_path t ht,deterministic]
  abel

lemma Process.equation (p : Process (e.K 0) e.Z e.J n L T c g) (ht : t ∈ Ico 0 T) :
    e.equation ideal (deviation h c) L n t := by
  obtain ⟨Ω,mΩ,μ,hμ,W,hw,hg,hp⟩ := p.slice t (Ico_subset_Icc_self ht)
  obtain ⟨hi,hr,hm,Y,hy,hq,hk⟩ := hp ht.2
  have ha : Differentiable ℂ (angularMean μ W) := by
    have he : angularMean μ W = coordinates 1 (g t) := by
      ext1 z
      exact (hg _ _ (spectral_ne 1 z.1) (spectral_ne 1 z.2)).symm
    rw [he]
    exact entire_angles (p.analytic t (Ico_subset_Icc_self ht))
  have hc (x y : Point) : (mode 1 y - mode 1 x) * c t (x,y) =
      2 * mode 1 y * (kernelMean μ W (mode 1 x,mode 1 y) - 1) := by
    have hu (x : Point) : mode 1 x ≠ 0 := _root_.Circle.coe_ne_zero _
    rw [p.formula t (Ico_subset_Icc_self ht),hg _ _ (hu x) (hu y)]
  obtain ⟨ho,hj⟩ := commutator h.shift h.initial hc
  refine ⟨Ω,mΩ,μ,hμ,n,W,Y,rfl,?_,hy,?_,?_,?_⟩
  · rw [h.mean c ht.1]
    exact ⟨hw,hi,hr,ha,ho,hm⟩
  · rw [h.mean c ht.1]
    exact hj
  · rw [h.mean c ht.1]
    exact hq
  · rw [h.mean c ht.1]
    intro v
    exact (hk v).congr (fun r hr => by rw [h.mean c hr]) (by rw [h.mean c ht.1])

theorem Process.moving (p : Process (e.K 0) e.Z e.J n L T c g) :
    Moving e ideal (deviation h c) L n T where
  initial := by rw [deviation,p.initial,h.start,sub_zero]
  continuous := p.continuous.sub (h.differentiable.continuousOn.mono Icc_subset_Ici_self)
  derivative t ht := (p.derivative t ht).sub
    ((h.differentiable t ht.1).mono (Ici_subset_Ici.mpr ht.1))
  self t ht := by rw [h.mean c ht.1]; exact p.self t ht
  reversal t ht := by rw [h.mean c ht.1]; exact p.reversal t ht
  evolution _ := p.equation h

include h in
theorem Process.dynamics (p : Process (e.K 0) e.Z e.J n L T c g) (ht : 0 ≤ T) :
    Dynamics (g T - m T) L n T := by
  let _ := Circle.nontrivial
  exact ⟨Columns,inferInstance,inferInstance,inferInstance,G,inferInstance,inferInstance,
    inferInstance,Space,inferInstance,inferInstance,inferInstance,Circle.nontrivial,e,ideal,deviation h c,_,
    p.moving h,h.spectrum ht (p.formula T ⟨ht,le_rfl⟩)⟩

end Kpz.Profile.UniformColour.Certificate.Square.Circle
