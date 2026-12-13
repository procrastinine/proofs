module

public import Quench.Three.Characters.ModularRigidity

/-!
# Applying modular rigidity to one variable of a kernel

The span of the slices is stable because either modular substitution
can be moved to the fixed variable. The vacuum-phase part of a slice
is determined by the leading coefficient at the cusp.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open FourPhase

local notation "∞ᵢ" => (comap Complex.im (atTop : Filter ℝ))

variable {K : ℂ → ℂ → ℂ} {p : Index → ℂ → ℂ → ℂ} {C : ℂ → ℂ} {z t : ℂ}

structure Slices (K : ℂ → ℂ → ℂ) (p : Index → ℂ → ℂ → ℂ) (C : ℂ → ℂ) : Prop where
  diff : ∀ z t : ℂ, 0 < z.im → 0 < t.im → DifferentiableAt ℂ (fun u => K u t) z
  lead : ∀ t : ℂ, 0 < t.im → Lead (fun u => K u t) (C t)
  split : ∀ t : ℂ, 0 < t.im → Split (fun u => K u t) (fun i u => p i u t)
  T : ∀ z t : ℂ, 0 < z.im → 0 < t.im → K (z+1) t = K z (t+1)
  S : ∀ z t : ℂ, 0 < z.im → 0 < t.im → K (-(1/z)) t = K z (-(1/t))

def slice (K : ℂ → ℂ → ℂ) (t z : ℂ) := if 0 < z.im then K z t else 0

theorem slice_eq (K : ℂ → ℂ → ℂ) (t : ℂ) (hz : 0 < z.im) : slice K t z = K z t :=
  ite_eq_left hz

def slices (K : ℂ → ℂ → ℂ) := Submodule.span ℂ {F | ∃ t : ℂ, 0 < t.im ∧ F = slice K t}

theorem slice_mem (K : ℂ → ℂ → ℂ) (ht : 0 < t.im) : slice K t ∈ slices K :=
  Submodule.subset_span ⟨t,ht,rfl⟩

theorem slices_induction {P : (ℂ → ℂ) → Prop}
    (hm : ∀ t : ℂ, 0 < t.im → P (slice K t)) (h₀ : P 0)
    (ha : ∀ F G, P F → P G → P (F+G)) (hs : ∀ (a : ℂ) F, P F → P (a • F))
    {F} (hF : F ∈ slices K) : P F := by
  refine Submodule.span_induction (p := fun G _ => P G) ?_ h₀
    (fun F G _ _ => ha F G) (fun a F _ => hs a F) hF
  rintro _ ⟨t,ht,rfl⟩
  exact hm _ ht

namespace Slices

variable (h : Slices K p C)
include h

theorem sliced_lead (ht : 0 < t.im) : Lead (slice K t) (C t) := by
  refine (h.lead t ht).congr ?_
  filter_upwards [(tendsto_comap : Tendsto Complex.im ∞ᵢ atTop).eventually
    (eventually_gt_atTop 0)] with z hz using (slice_eq K t hz).symm

theorem sliced_split (ht : 0 < t.im) : Split (slice K t) (fun i u => p i u t) :=
  ⟨fun z hz => (slice_eq K t hz).trans ((h.split t ht).value z hz),(h.split t ht).shift⟩

theorem regular (ht : 0 < t.im) : Regular (slice K t) := by
  refine ⟨fun _ hz => ite_eq_right hz,?_,⟨_,h.sliced_lead ht⟩,_,h.sliced_split ht⟩
  intro z hz
  exact (h.diff z t hz ht).congr_of_eventuallyEq
    ((Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)).mono
      fun _ hu => slice_eq K t hu)

theorem translated (ht : 0 < t.im) :
    (fun z => slice K t (z+1)) = slice K (t+1) := by
  funext z
  by_cases hz : 0 < z.im
  · simp [slice,hz,h.T z t hz ht]
  simp [slice,hz]

theorem inverted (ht : 0 < t.im) :
    (fun z => slice K t (-(1/z))) = slice K (-(1/t)) := by
  funext z
  by_cases hz : 0 < z.im
  · rw [slice_eq K _ (pos_inverse hz),slice_eq K _ hz,h.S z t hz ht]
  have hu : ¬0 < (-(1/z)).im := fun hu => hz (by simpa using pos_inverse hu)
  rw [slice,slice,ite_eq_right hu,ite_eq_right hz]

def space (h : Slices K p C) : Space where
  V := slices K
  good _ hF := slices_induction (fun _ => h.regular) Regular.zero
    (fun _ _ => Regular.add) (fun a _ h => h.smul a) hF
  translate _ hF := by
    refine slices_induction (P := fun F => (fun z => F (z+1)) ∈ slices K) ?_
      ((slices K).zero_mem) (fun _ _ => (slices K).add_mem)
      (fun a _ => (slices K).smul_mem a) hF
    intro t ht
    rw [h.translated ht]
    exact slice_mem K (by simpa using ht)
  invert _ hF := by
    refine slices_induction (P := fun F => (fun z => F (-(1/z))) ∈ slices K) ?_
      ((slices K).zero_mem) (fun _ _ => (slices K).add_mem)
      (fun a _ => (slices K).smul_mem a) hF
    intro t ht
    rw [h.inverted ht]
    exact slice_mem K (pos_inverse ht)

theorem first (hz : 0 < z.im) (ht : 0 < t.im) : p 0 z t = C t * f 0 z := by
  let F : h.space.V := ⟨slice K t,slice_mem K ht⟩
  exact (h.space.projected (F := F) (h.sliced_split ht) 0 hz).symm.trans
    (h.space.projected_value (F := F) (h.sliced_lead ht) hz)

theorem zero (hc : ∀ t : ℂ, 0 < t.im → C t = 0) (hz : 0 < z.im) (ht : 0 < t.im) :
    K z t = 0 := by
  have h₀ (F : h.space.V) : Lead F.val 0 := by
    refine slices_induction (P := fun G => Lead G 0) ?_ (Lead.of_decay tendsto_const_nhds) ?_ ?_
      F.property
    · intro v hv
      rw [← hc v hv]
      exact h.sliced_lead hv
    · intro F G hF hG
      have hh := hF.add hG
      rw [add_zero] at hh
      exact hh
    intro a F hF
    have hh := hF.mul a
    rw [mul_zero] at hh
    exact hh
  let F : h.space.V := ⟨slice K t,slice_mem K ht⟩
  rw [← slice_eq K t hz]
  exact congrArg (fun G : h.space.V => G.val z) (h.space.vanishing h₀ F)

end Slices

theorem Slices.unique {D : ℂ → ℂ}
    (h : Slices K p C) (k : Slices (fun t z => K z t) (fun i t z => p i z t) D)
    (hc : Lead C 0) (hz : 0 < z.im) (ht : 0 < t.im) : K z t = 0 := by
  obtain ⟨v,hv,hf⟩ := character_nonzero
  apply h.zero _ hz ht
  have he (u : ℂ) (hu : 0 < u.im) : C u * f 0 v = D v * f 0 u :=
    (h.first hv hu).symm.trans (k.first hu hv)
  have hd : Lead (fun u => D v * f 0 u) 0 := by
    have hh := hc.mul (f 0 v)
    rw [mul_zero] at hh
    refine hh.congr ?_
    filter_upwards [(tendsto_comap : Tendsto Complex.im ∞ᵢ atTop).eventually
      (eventually_gt_atTop 0)] with u hu
    rw [mul_comm,he u hu]
  have hd' := ((character_lead 0).mul (D v)).unique hd
  simp only [ite_true,mul_one] at hd'
  intro u hu
  exact (mul_eq_zero.mp ((he u hu).trans (by rw [hd',zero_mul]))).resolve_right hf

end Quench.Potts.Three.Modular
end
