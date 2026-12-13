import Kpz.Headline.TraceGreenMoment
import Kpz.Profile.JetTest

/-!
# Comparing the flux at two widths

The incoming source is the same for both widths and therefore cancels.
The remaining defect is tested only between the two cutoff regions.
Translations in rapidity commute with this defect.
-/

noncomputable section

open Real Set Filter MeasureTheory
namespace Kpz.Headline.Static.Comparison.Green
open Kpz.Profile.Scatter.Cell Kpz.Profile.Cut.Jet

variable {d n : ℕ} {e L M δ E : ℝ} {C : Cutoff}

def move (p : Response d) (δ : ℝ) : Response d where
  p i u := p.p i (u+δ)
  measurable i := (p.measurable i).comp (measurable_id.add_const _)
  bound i u := p.bound i (u+δ)

lemma move_defect (p : Response d) (δ : ℝ) (a : Plane d) (n : ℕ) (u : ℝ) :
    (move p δ).defect a n u = p.defect a n (u+δ) := by
  unfold Response.defect
  have hh : extend ((move p δ).outward a n) u = extend (p.outward a n) (u+δ) := by
    rw [Kpz.Profile.Cut.Jet.extend,Kpz.Profile.Cut.Jet.extend,←integral_add_left_eq_self
      (fun y => strip (u+δ-y)*p.outward a n y) δ]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [show u+δ-(δ+y)=u-y by ring,add_comm δ y]
    rfl
  rw [hh]
  rfl

def testedFlux (p : Response d) (C : Cutoff) (j : Fin 2) (M : ℝ) :=
  ∑ n ∈ Finset.range ⌊3*M⌋₊, mask C M n * divergence (p.flux j) n

def residual (p : Response d) (j : Fin 2) (a : Plane d) (n : ℕ) :=
  ∫ u, inward j a n u * p.defect a n u

def layer (p : Response d) (j : Fin 2) (n : ℕ) :=
  ∑ a : Plane d, residual p j a n

lemma test_expand (p : Response d) (C : Cutoff) (j : Fin 2) (hM : 4 ≤ M)
    (hl : M ≤ L) :
    testedFlux p C j M =
      ∑ n ∈ Finset.range ⌊3*L⌋₊, mask C M n * divergence (p.flux j) n := by
  apply Finset.sum_subset (Finset.range_mono (Nat.floor_mono
    (mul_le_mul_of_nonneg_left hl (by norm_num))))
  intro n _ hn
  have ht := (not_lt.mp (mt Finset.mem_range.mpr hn))
  have hv := Nat.lt_floor_add_one (3*M)
  have h₁ : (⌊3*M⌋₊:ℝ) ≤ n := by exact_mod_cast ht
  rw [mask,C.scale_right (by linarith : 0 < M) (by linarith : 2*M ≤ (n:ℝ)+1),zero_mul]

lemma mask_abs (C : Cutoff) (M L : ℝ) (n : ℕ) :
    |mask C L n-mask C M n| ≤ 1 := by
  obtain ⟨a,b⟩ := mask_range C M n
  obtain ⟨c,d⟩ := mask_range C L n
  rw [abs_le]
  constructor <;> linarith

lemma mask_support (hM : 4 ≤ M) (hl : M ≤ L) (hn : mask C L n-mask C M n ≠ 0) :
    M ≤ (n:ℝ)+1 ∧ (n:ℝ)+1 ≤ 2*L := by
  have h : 0 < M := by linarith
  have h' := h.trans_le hl
  constructor
  · by_contra! hu
    exact hn (by rw [mask,mask,C.scale_left h' (hu.le.trans hl),C.scale_left h hu.le,sub_self])
  · by_contra! hu
    exact hn (by rw [mask,mask,C.scale_right h' hu.le,
      C.scale_right h (by linarith : 2*M ≤ (n:ℝ)+1),sub_self])

theorem flux_sub (p : Response d) (hd : 2 ≤ d) (C : Cutoff) (j : Fin 2)
    (hM : 4 ≤ M) (hl : M ≤ L) :
    testedFlux p C j M - testedFlux p C j L =
      ∑ n ∈ Finset.range ⌊3*L⌋₊, (mask C L n-mask C M n)*layer p j n := by
  rw [test_expand p C j hM hl,testedFlux,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : n = 0
  · rw [hn,mask_zero C hM,mask_zero C (hM.trans hl),sub_self,sub_self,zero_mul]
  have hb := p.reciprocity n j hd (kernelLaw d) 0
  simp only [source,ite_eq_right hn,zero_add] at hb
  rw [←mul_sub_right_distrib,←neg_sub (mask C L n)]
  unfold layer residual
  rw [←hb]
  ring

lemma residual_integrable (p : Response d) (a : Plane d) (n : ℕ) {g : ℝ → ℝ}
    (hg : Integrable g) : Integrable (fun u => g u*p.defect a n u) := by
  simp_rw [Response.defect,mul_sub]
  exact (Kpz.Profile.Cut.integrable_weighted_at hg p.measurable p.bound (a,n)).sub
    (p.extend_test a n hg)

lemma residual_move (p : Response d) (a : Plane d) (n : ℕ) (δ : ℝ) :
    residual (move p δ) 0 a n =
      ∫ u, inward 0 a n (u-δ) * p.defect a n u := by
  rw [residual,←integral_add_left_eq_self
    (fun y => inward 0 a n (y-δ)*p.defect a n y) δ]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [add_comm δ y,add_sub_cancel_right,move_defect]

lemma residual_remainder (p : Response d) (a : Plane d) (n : ℕ) (δ : ℝ) :
    residual (move p δ) 0 a n - residual p 0 a n - δ*residual p 1 a n =
      ∫ u, (inward 0 a n (u-δ)-inward 0 a n u-δ*inward 1 a n u) * p.defect a n u := by
  have hi : Integrable (fun u => inward 0 a n (u-δ)) :=
    (inward_integrable a 0 n).comp_sub_right δ
  have h₀ := residual_integrable p a n (inward_integrable a 0 n)
  have h₁ := residual_integrable p a n (inward_integrable a 1 n)
  have h₂ := residual_integrable p a n hi
  have h₃ : Integrable (fun u => inward 0 a n (u-δ)*p.defect a n u-
      inward 0 a n u*p.defect a n u) := h₂.sub h₀
  rw [residual_move,residual,residual,← integral_const_mul,
    ← integral_sub h₂ h₀,← integral_sub h₃ (h₁.const_mul δ)]
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only
  ring

end Kpz.Headline.Static.Comparison.Green
