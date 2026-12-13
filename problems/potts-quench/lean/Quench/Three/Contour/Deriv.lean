module

public import Quench.Three.Contour.Class
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local differentiation of logarithmic pairings

A local representative takes complex values and can be differentiated
without choosing a global cut. Its derivative controls the exponential
character of the class, so a vanishing derivative gives constancy even
if the representatives change from point to point.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]

def HasLocalDeriv (F : 𝕜 → Cylinder) (v : ℂ) (z : 𝕜) :=
  ∃ f : 𝕜 → ℂ, HasDerivAt f v z ∧ F =ᶠ[𝓝 z] fun w => res (f w)

namespace HasLocalDeriv

variable {F G : 𝕜 → Cylinder} {u v : ℂ} {z : 𝕜}

theorem of_deriv {f : 𝕜 → ℂ} (h : HasDerivAt f v z) :
    HasLocalDeriv (fun w => res (f w)) v z := ⟨f,h,EventuallyEq.rfl⟩

theorem const (a : Cylinder) (z : 𝕜) : HasLocalDeriv (fun _ => a) 0 z := by
  obtain ⟨c,rfl⟩ := res_surjective a
  exact of_deriv (hasDerivAt_const z c)

theorem congr (h : HasLocalDeriv F v z) (he : G =ᶠ[𝓝 z] F) :
    HasLocalDeriv G v z := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨f,hf,he.trans h⟩

theorem add (hf : HasLocalDeriv F u z) (hg : HasLocalDeriv G v z) :
    HasLocalDeriv (fun w => F w + G w) (u+v) z := by
  obtain ⟨f,hf,h₁⟩ := hf
  obtain ⟨g,hg,h₂⟩ := hg
  refine ⟨_,hf.add hg,?_⟩
  filter_upwards [h₁,h₂] with w hw hw'
  rw [hw,hw',Pi.add_apply,map_add]

theorem sub (hf : HasLocalDeriv F u z) (hg : HasLocalDeriv G v z) :
    HasLocalDeriv (fun w => F w - G w) (u-v) z := by
  obtain ⟨f,hf,h₁⟩ := hf
  obtain ⟨g,hg,h₂⟩ := hg
  refine ⟨_,hf.sub hg,?_⟩
  filter_upwards [h₁,h₂] with w hw hw'
  rw [hw,hw',Pi.sub_apply,map_sub]

theorem neg (hf : HasLocalDeriv F u z) :
    HasLocalDeriv (fun w => -F w) (-u) z := by
  simpa only [zero_sub] using (const 0 z).sub hf

theorem sum {ι : Type*} {s : Finset ι} {H : ι → 𝕜 → Cylinder} {d : ι → ℂ}
    (h : ∀ i ∈ s, HasLocalDeriv (H i) (d i) z) :
    HasLocalDeriv (fun w => ∑ i ∈ s, H i w) (∑ i ∈ s, d i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0 z
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem nsmul (hf : HasLocalDeriv F u z) (n : ℕ) :
    HasLocalDeriv (fun w => n • F w) ((n:ℂ)*u) z := by
  induction n with
  | zero => simpa using const 0 z
  | succ n ih =>
    simp only [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact ih.add hf

theorem comp {f : 𝕜 → ℂ} {A : ℂ → Cylinder} (h : HasLocalDeriv A v (f z))
    (hf : HasDerivAt f u z) : HasLocalDeriv (fun w => A (f w)) (v*u) z := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨_,HasDerivAt.comp z ha hf,hf.continuousAt.eventually he⟩

theorem exp_deriv (h : HasLocalDeriv F u z) :
    HasDerivAt (fun w => character (F w)) (character (F z) * (u/period)) z := by
  obtain ⟨f,hf,he⟩ := h
  rw [he.eq_of_nhds,character_res]
  refine (hf.div_const period).cexp.congr_of_eventuallyEq ?_
  filter_upwards [he] with w hw
  rw [hw,character_res]

end HasLocalDeriv

theorem local_constant {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    {U : Set 𝕜} {F : 𝕜 → Cylinder} {x y : 𝕜}
    (ho : IsOpen U) (hc : IsPreconnected U)
    (h : ∀ z ∈ U, HasLocalDeriv F 0 z) (hx : x ∈ U) (hy : y ∈ U) : F x = F y := by
  apply character_injective
  have hd (z : 𝕜) (hz : z ∈ U) := (h z hz).exp_deriv
  exact ho.is_const_of_deriv_eq_zero hc (fun _ hz => (hd _ hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => by simpa using (hd _ hz).deriv) hx hy

end Quench.Potts.Contour
end
