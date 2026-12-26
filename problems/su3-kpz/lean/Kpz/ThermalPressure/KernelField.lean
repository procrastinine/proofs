import Kpz.ThermalPressure.KernelHolomorphic

/-!
# Continuation of thermal cut correlations

A matrix family holomorphic in each of two rapidities gives finite cut
expectations with a uniform local bound. If the expectations converge at
real rapidities, their limit extends to the whole bistrip.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure.Kernel

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Separate holomorphy on the bistrip together with joint continuity. -/
structure StripField (f : ℂ → ℂ → E) : Prop where
  left : ∀ z ∈ strip, DifferentiableOn ℂ (fun w => f w z) strip
  right : ∀ w ∈ strip, DifferentiableOn ℂ (f w) strip
  continuous : ContinuousOn (Function.uncurry f) (strip ×ˢ strip)

namespace StripField

lemma const (a : E) : StripField (fun _ _ => a) :=
  ⟨fun _ _ => differentiableOn_const _,fun _ _ => differentiableOn_const _,continuousOn_const⟩

lemma first {f : ℂ → E} (h : DifferentiableOn ℂ f strip) : StripField (fun w _ => f w) :=
  ⟨fun _ _ => h,fun _ _ => differentiableOn_const _,
    h.continuousOn.comp continuousOn_fst fun _ hp => hp.1⟩

lemma second {f : ℂ → E} (h : DifferentiableOn ℂ f strip) : StripField (fun _ z => f z) :=
  ⟨fun _ _ => differentiableOn_const _,fun _ _ => h,
    h.continuousOn.comp continuousOn_snd fun _ hp => hp.2⟩

lemma add {f g : ℂ → ℂ → E} (hf : StripField f) (hg : StripField g) :
    StripField (fun w z => f w z + g w z) :=
  ⟨fun z hz => (hf.left z hz).add (hg.left z hz),fun w hw => (hf.right w hw).add (hg.right w hw),
    hf.continuous.add hg.continuous⟩

lemma map {f : ℂ → ℂ → E} (hf : StripField f) (L : E →L[ℂ] F) :
    StripField (fun w z => L (f w z)) :=
  ⟨fun z hz => L.differentiable.comp_differentiableOn (hf.left z hz),
    fun w hw => L.differentiable.comp_differentiableOn (hf.right w hw),
    L.continuous.comp_continuousOn hf.continuous⟩

lemma mul_scalar {f g : ℂ → ℂ → ℂ} (hf : StripField f) (hg : StripField g) :
    StripField (fun w z => f w z * g w z) :=
  ⟨fun z hz => (hf.left z hz).mul (hg.left z hz),fun w hw => (hf.right w hw).mul (hg.right w hw),
    hf.continuous.mul hg.continuous⟩

lemma local_bound {f : ℂ → ℂ → E} (hf : StripField f) {a b : ℂ} (ha : a ∈ strip)
    (hb : b ∈ strip) : ∃ U ∈ 𝓝 a, ∃ V ∈ 𝓝 b, ∀ w ∈ U, ∀ z ∈ V, ‖f w z‖ ≤ ‖f a b‖ + 1 := by
  have hc := (hf.continuous.continuousAt ((strip_open.prod strip_open).mem_nhds
    (show (a,b) ∈ strip ×ˢ strip from ⟨ha,hb⟩))).norm
  have he := hc.eventually (gt_mem_nhds (lt_add_one ‖f a b‖))
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp he
  refine ⟨U,hU,V,hV,fun w hw z hz => ?_⟩
  have hp := h (Set.mk_mem_prod hw hz)
  exact (show ‖f w z‖ < _ from hp).le

end StripField
end

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma StripField.mul {f g : ℂ → ℂ → Matrix ι ι ℂ} (hf : StripField f) (hg : StripField g) :
    StripField (fun w z => f w z * g w z) :=
  ⟨fun z hz => (hf.left z hz).mul (hg.left z hz),fun w hw => (hf.right w hw).mul (hg.right w hw),
    hf.continuous.mul hg.continuous⟩

lemma StripField.hom {f : ℂ → ℂ → Matrix ι ι ℂ} (hf : StripField f)
    (L : Matrix ι ι ℂ →ₐ[ℂ] Matrix κ κ ℂ) : StripField (fun w z => L (f w z)) :=
  hf.map L.toLinearMap.toContinuousLinearMap

end

variable {d : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  (η : Bond d) (β : ℝ)

/-- Holomorphic data for the energy at a cut. -/
structure CutField (d : ℕ) (α : Type) [Fintype α] [DecidableEq α] where
  R : ℂ → ℂ → Term α d
  S : ℂ → ℂ → Term α d
  Y : ℂ → ℂ → Term α d
  gate : StripField R
  inverse : StripField S
  out : StripField Y

/-- Observables on the growing interval, bounded near every pair of rapidities. -/
structure Observables (A : ∀ n, ℂ → ℂ → Joint α d (edges n+1)) : Prop where
  field : ∀ n, StripField (A n)
  bounded : ∀ a ∈ strip, ∀ b ∈ strip, ∃ U ∈ 𝓝 a, ∃ V ∈ 𝓝 b, ∃ M : ℝ,
    ∀ n, ∀ w ∈ U, ∀ z ∈ V, ‖A n w z‖ ≤ M

omit [NeZero d] [Nonempty α] in
lemma aux_norm {n : ℕ} (Q : Matrix α α ℂ) : ‖auxHom α (Cfg d n) Q‖ ≤ ‖Q‖ :=
  NonUnitalStarAlgHom.norm_apply_le
    ({ auxHom α _ with map_star' := fun X => (conjTranspose_auxHom X).symm } :
      Matrix α α ℂ →⋆ₐ[ℂ] Joint α d n) Q

omit [NeZero d] [Nonempty α] in
lemma Observables.register {O : ℂ → ℂ → Matrix α α ℂ} (h : StripField O) :
    Observables (fun n w z => auxHom α (Cfg d (edges n+1)) (O w z)) where
  field n := h.hom (auxHom α _)
  bounded a ha b hb := by
    obtain ⟨U,hU,V,hV,hb⟩ := h.local_bound ha hb
    exact ⟨U,hU,V,hV,_,fun n w hw z hz => (aux_norm _).trans (hb w hw z hz)⟩

namespace CutField

def energy (D : CutField d α) (n : ℕ) (w z : ℂ) := Kernel.energy η (D.R w z) (D.S w z) (D.Y w z) n

theorem kernel (D : CutField d α) {A : ∀ n, ℂ → ℂ → Joint α d (edges n+1)}
    (hA : Observables A) {f : ℝ → ℝ → ℂ}
    (hr : ∀ u v : ℝ, Tendsto (fun n => raw η β (D.energy η n u v) (A n u v)) atTop (𝓝 (f u v))) :
    ∃ K : StripKernel f, ∀ w ∈ strip, ∀ z ∈ strip,
      Tendsto (fun n => raw η β (D.energy η n w z) (A n w z)) atTop (𝓝 (K.K w z)) := by
  refine StripApproximation.kernel (F:=fun n w z => raw η β (D.energy η n w z) (A n w z))
    ⟨fun n z hz => ?_,fun n w hw => ?_,fun a ha b hb => ?_,hr⟩
  · exact raw_differentiable η β (energy_differentiable η (D.gate.left z hz)
      (D.inverse.left z hz) (D.out.left z hz) n) ((hA.field n).left z hz)
  · exact raw_differentiable η β (energy_differentiable η (D.gate.right w hw)
      (D.inverse.right w hw) (D.out.right w hw) n) ((hA.field n).right w hw)
  obtain ⟨U₁,hU₁,V₁,hV₁,h₁⟩ := D.gate.local_bound ha hb
  obtain ⟨U₂,hU₂,V₂,hV₂,h₂⟩ := D.inverse.local_bound ha hb
  obtain ⟨U₃,hU₃,V₃,hV₃,h₃⟩ := D.out.local_bound ha hb
  obtain ⟨U₄,hU₄,V₄,hV₄,M,h₄⟩ := hA.bounded a ha b hb
  let r := ‖D.R a b‖ + 1
  let s := ‖D.S a b‖ + 1
  let B := (‖D.Y a b‖ + 1) + r*‖η.h‖*s + ‖η.h‖
  refine ⟨(U₁ ∩ U₂) ∩ (U₃ ∩ U₄),inter_mem (inter_mem hU₁ hU₂) (inter_mem hU₃ hU₄),
    (V₁ ∩ V₂) ∩ (V₃ ∩ V₄),inter_mem (inter_mem hV₁ hV₂) (inter_mem hV₃ hV₄),
    2 * centrePrice η (-β) B 2 * M,?_⟩
  rintro n w ⟨⟨h₁',h₂'⟩,h₃',h₄'⟩ z ⟨⟨k₁,k₂⟩,k₃,k₄⟩
  refine (raw_bound η β _ _ _ (A n w z) (B:=B) ?_).trans
    (mul_le_mul_of_nonneg_left (h₄ n w h₄' z k₄) (by unfold centrePrice; positivity))
  unfold size B
  refine add_le_add (add_le_add (h₃ w h₃' z k₃) ?_) le_rfl
  exact mul_le_mul (mul_le_mul_of_nonneg_right (h₁ w h₁' z k₁) (norm_nonneg _))
    (h₂ w h₂' z k₂) (norm_nonneg _) (by unfold r; positivity)

end CutField

/-- Division by a kernel with no zeros in the bistrip. -/
lemma divide {f g h : ℝ → ℝ → ℂ} (K : StripKernel f) (D : StripKernel g)
    (h₀ : ∀ w ∈ strip, ∀ z ∈ strip, D.K w z ≠ 0) (he : ∀ u v, f u v = h u v * g u v) :
    ∃ P : StripKernel h, ∀ w z, P.K w z = K.K w z / D.K w z :=
  ⟨{ K := fun w z => K.K w z / D.K w z
     real := fun u v => by
       have hz := h₀ u (strip_real u) v (strip_real v)
       rw [div_eq_iff hz,K.real,D.real,he]
     left := fun z hz => (K.left z hz).div (D.left z hz) fun w hw => h₀ w hw z hz
     right := fun w hw => (K.right w hw).div (D.right w hw) fun z hz => h₀ w hw z hz
     continuous := K.continuous.div D.continuous fun p hp => h₀ p.1 hp.1 p.2 hp.2 },
    fun _ _ => rfl⟩

end Kpz.ThermalPressure.Kernel
