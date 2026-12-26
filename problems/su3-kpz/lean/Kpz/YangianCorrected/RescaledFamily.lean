import Kpz.YangianCorrected.MarkedPlacement
import Kpz.YangianCorrected.UnitaryWindows

/-!
# A family with one rescaled correction

For a real parameter a row with a varied correction is the row of another family, in which this correction is rescaled. All tests and bounds pass to this family. Its rows
are therefore unitary up to small errors, and they have the same exchange relations. To first order in the parameter the row changes by the end term.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected
open Axis

theorem Cartesian.Vector.real_smul {A : Type*} [Ring A] [Algebra ℂ A] [Algebra ℝ A] [SMulCommClass ℂ ℝ A] {q j : Cartesian A} (h : Vector q j) (c : ℝ) : Vector q (c•j) := by
  have hl (x y : A) : ⁅x,c•y⁆ = c•⁅x,y⁆ := by
    rw [Ring.lie_def,Ring.lie_def,mul_smul_comm,smul_mul_assoc]
    rw [Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,mul_sub]
  have hz : c•(0:A) = 0 := by rw [Algebra.smul_def,mul_zero]
  have hn (x : A) : c•(-(Complex.I•x)) = -(Complex.I•c•x) := by rw [Algebra.smul_def,mul_neg,← Algebra.smul_def,smul_comm]
  have hi (x : A) : c•(Complex.I•x) = Complex.I•c•x := smul_comm _ _ _
  constructor <;> simp only [Pi.smul_apply,hl,h.xx,h.xy,h.xz,h.yx,h.yy,h.yz,h.zx,h.zy,h.zz,hz,hn,hi]

section Taylor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem slope_bound {f : ℂ → E} {D : ℝ} (hf : Differentiable ℂ f) (h : ∀ z, ‖z‖ ≤ 1 → ‖f z-f 0‖ ≤ D) :
    Differentiable ℂ (dslope f 0) ∧ ∀ z, ‖z‖ ≤ 1 → ‖dslope f 0 z‖ ≤ D := by
  have hd : Differentiable ℂ (dslope f 0) := differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn)
  refine ⟨hd,fun z hz => ?_⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U:=Metric.ball (0:ℂ) 1) Metric.isBounded_ball hd.diffContOnCl (fun w hw => ?_)
    (by rw [closure_ball _ one_ne_zero]; simpa using hz)
  rw [frontier_ball _ one_ne_zero,mem_sphere_zero_iff_norm] at hw
  have hw₀ : w ≠ 0 := by rintro rfl; simp at hw
  rw [dslope_of_ne _ hw₀,slope_def_module,sub_zero,norm_smul,norm_inv,hw,inv_one,one_mul]
  exact h w hw.le

/-- The remainder of the expansion of an entire function to first order. -/
theorem entire_remainder {f : ℂ → E} {D : ℝ} (hf : Differentiable ℂ f) (h : ∀ z, ‖z‖ ≤ 1 → ‖f z-f 0‖ ≤ D) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖f w-f 0-w•deriv f 0‖ ≤ 2*D*‖w‖^2 := by
  obtain ⟨h₁,h₂⟩ := slope_bound hf h
  obtain ⟨-,h₄⟩ := slope_bound (D:=2*D) h₁ fun z hz => (norm_sub_le _ _).trans (by linarith [h₂ z hz,h₂ 0 (by simp)])
  have e₁ (g : ℂ → E) : g w-g 0 = w•dslope g 0 w := by
    have := sub_smul_dslope g 0 w
    rw [sub_zero] at this
    exact this.symm
  have e₂ : f w-f 0-w•deriv f 0 = w•(w•dslope (dslope f 0) 0 w) := by
    rw [← e₁ (dslope f 0),e₁ f,dslope_same,smul_sub]
  rw [e₂,norm_smul,norm_smul]
  calc _ ≤ ‖w‖*(‖w‖*(2*D)) := by gcongr; exact h₄ w hw
    _ = _ := by ring

end Taylor

namespace Cartesian.Family

variable {ι α : Type} [Fintype α] [DecidableEq α]
variable {F : Family ι (Mat α)} {t : Finset ι} {m l k n L r p s : ℕ} {K : ℝ}

open Kpz.Yangian.Corrected.Symmetric Fundamental
variable [DecidableEq ι] {i : ι} {j : ℕ}

private theorem scaled_term (F : Family ι (Mat α)) (i j : ι) (c : ℝ) : ∃ c' : ℝ, Function.update F.z i (c•F.z i) j = c'•F.z j ∧ c' = if j = i then c else 1 := by
  by_cases h : j = i
  · subst h
    exact ⟨c,by rw [Function.update_self],by simp⟩
  · exact ⟨1,by rw [Function.update_of_ne h,one_smul],by simp [h]⟩

/-- The family in which one correction is multiplied by a real number. -/
def rescale (F : Family ι (Mat α)) (i : ι) (c : ℝ) : Family ι (Mat α) where
  S := F.S
  z := Function.update F.z i (c•F.z i)
  lo := F.lo
  hi := F.hi
  support := F.support
  spin := F.spin
  separate := F.separate
  local_site j x h a b := by
    obtain ⟨c',e,-⟩ := scaled_term F i j c
    rw [e]
    have := F.local_site j x h a b
    rw [Ring.lie_def] at this ⊢
    rw [Pi.smul_apply,smul_mul_assoc,mul_smul_comm,← smul_sub,this,smul_zero]
  local_term j k h a b := by
    obtain ⟨c',e,-⟩ := scaled_term F i j c
    obtain ⟨c'',e',-⟩ := scaled_term F i k c
    rw [e,e']
    have := F.local_term j k h a b
    rw [Ring.lie_def] at this ⊢
    rw [Pi.smul_apply,Pi.smul_apply,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_comm c'' c',← smul_sub,← smul_sub,this,smul_zero,smul_zero]
  vector j := by
    obtain ⟨c',e,-⟩ := scaled_term F i j c
    rw [e]
    exact (F.vector j).real_smul c'

theorem rescale_term (F : Family ι (Mat α)) (i j : ι) (c : ℝ) : (F.rescale i c).z j = (if j = i then c else 1)•F.z j := by
  obtain ⟨c',e,e'⟩ := scaled_term F i j c
  change Function.update F.z i (c•F.z i) j = _
  rw [e,e']

theorem rescale_test (F : Family ι (Mat α)) (i : ι) (c : ℝ) (m n : ℕ) (u : Finset ι) (v : ι → ℝ) :
    (F.rescale i c).test m n u v ↔ F.test m n u fun j => v j*(if j = i then c else 1) := by
  have h : (F.rescale i c).Z m n u v = F.Z m n u fun j => v j*(if j = i then c else 1) := by
    unfold Z
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [rescale_term,smul_smul]
  unfold test
  rw [h]
  rfl

theorem Tested.rescale (h : F.Tested t r) (i : ι) (c : ℝ) : (F.rescale i c).Tested t r where
  width := h.width
  hermitian := ⟨h.hermitian.spin,fun j a => by
    rw [rescale_term,Pi.smul_apply,conjTranspose_smul,star_trivial,h.hermitian.term]⟩
  samples m n hm _ u hu hu' _ _ v _ := (F.rescale_test i c m n u v).mpr (h.all hm hu hu' _)

theorem Windows.rescale (h : F.Windows t L K) (i : ι) {c : ℝ} (hc : |c| ≤ 2) : (F.rescale i c).Windows t L (2*K) := by
  intro m n hm hn
  have H := h m n hm hn
  refine ⟨by linarith [H.size],hn,fun x hx a => (H.spins x hx a).trans (by linarith [H.size]),?_⟩
  calc ∑ j ∈ F.active t m n, ‖(F.rescale i c).z j‖ ≤ ∑ j ∈ F.active t m n, 2*‖F.z j‖ := sum_le_sum fun j _ => by
        rw [rescale_term]
        have h₁ : ‖(if j = i then c else 1)•F.z j‖ ≤ |if j = i then c else 1| *‖F.z j‖ := by
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
          rw [Pi.smul_apply]
          refine (norm_smul_le _ _).trans ?_
          rw [Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ a) (abs_nonneg _)
        refine h₁.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        split
        · exact hc
        · norm_num
    _ = 2*∑ j ∈ F.active t m n, ‖F.z j‖ := (mul_sum _ _ _).symm
    _ ≤ 2*K := by linarith [H.terms]

/-- The series of the rescaled family is a series with a varied coefficient. -/
theorem rescale_series (F : Family ι (Mat α)) (t : Finset ι) (i : ι) (c : ℝ) (m n : ℕ) :
    (F.rescale i c).stepSeries t m n (fun _ => 1) = F.stepSeries t m n (Function.update (fun _ => 1) i (c:ℂ)) := by
  have h : ∑ j ∈ F.active t m n, (1:ℂ)•(F.rescale i c).encoded.term j = ∑ j ∈ F.active t m n, Function.update (fun _ => (1:ℂ)) i (c:ℂ) j•F.encoded.term j := by
    refine sum_congr rfl fun j _ => ?_
    change (1:ℂ)•double ((F.rescale i c).z j) = _•double (F.z j)
    rw [rescale_term,double_smul,one_smul]
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self,ite_eq_left rfl]
      ext a : 1
      exact (Complex.coe_smul _ _).symm
    · rw [Function.update_of_ne hj,ite_eq_right hj,one_smul,one_smul]
  change Fundamental.series (Corrected.total F.encoded.site m n) (-(ordered F.encoded.site m n+∑ j ∈ F.active t m n, (1:ℂ)•(F.rescale i c).encoded.term j)) = _
  rw [h]
  rfl

theorem rescale_away (F : Family ι (Mat α)) (t : Finset ι) (c : ℝ) (hi : i ∉ F.active t m n) :
    (F.rescale i c).stepSeries t m n (fun _ => 1) = F.stepSeries t m n (fun _ => 1) := by
  rw [rescale_series]
  have h := F.stepSeries_unchanged t hi (fun _ => 1) (c-1) 1
  rwa [insert,one_mul,add_sub_cancel] at h

/-- The row of the rescaled family is the row with a varied coefficient. -/
theorem rescale_model (F : Family ι (Mat α)) (t : Finset ι) (i : ι) (y : ℝ) (p s m n : ℕ) (x : ℂ) :
    (F.rescale i (1+y)).model t p s m n x = F.moved t p s m n x i (-Complex.I) (Complex.I*y) := by
  rw [model,rescale_series,moved,insert,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
  push_cast
  rfl

variable [Nonempty α] {b : ℝ} {x : ℂ}

/-- The change of the row to second order in the parameter. -/
theorem Tested.expansion (h : F.Tested t r) (hw : F.Windows t L K) (hR : Ready L K b p s) (hs : 4 ≤ s) (hm : m ≤ n) (hn : n-m ≤ L) (i : ι) (hx : ‖x‖ < b) {y : ℝ} (hy : |y| ≤ 1) :
    ‖(F.rescale i (1+y)).model t p s m n x-F.model t p s m n x*(1+(Complex.I*y:ℂ)•F.incoming t p s m n x i (-Complex.I))‖ ≤ 2*y^2 := by
  have hxb : ‖x‖ < b := hx
  have h₁ (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖F.moved t p s m n x i (-Complex.I) z-1‖ ≤ 1/2 := by
    rw [← h.insert_value hw hR hm hn 0 i hs (by simp) hz]
    refine (h.insert_trial hw hR hm hn 0 i hs (by simp) hz).close _ (fun _ => ?_) x hxb
    rw [norm_one]
    exact Real.one_le_sqrt.mpr (by exact_mod_cast hR.size.le)
  have h₂ := entire_remainder (D:=1) (F.moved_diff t p s m n x i (-Complex.I)) (fun z hz => by
    have e : F.moved t p s m n x i (-Complex.I) z-F.moved t p s m n x i (-Complex.I) 0 = (F.moved t p s m n x i (-Complex.I) z-1)-(F.moved t p s m n x i (-Complex.I) 0-1) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith [h₁ z hz,h₁ 0 (by simp)])) (w:=Complex.I*y) (by
      rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]; linarith)
  have hu : IsUnit (F.model t p s m n x) := (near_inverse (h.model_near hw hR hm hn hx)).1
  rw [moved_initial] at h₂
  have e₁ : F.model t p s m n x*(1+(Complex.I*y:ℂ)•F.incoming t p s m n x i (-Complex.I)) = F.model t p s m n x+(Complex.I*y:ℂ)•deriv (F.moved t p s m n x i (-Complex.I)) 0 := by
    rw [mul_add,mul_one,mul_smul_comm,incoming,← mul_assoc,Ring.mul_inverse_cancel _ hu,one_mul]
  rw [rescale_model,e₁,← sub_sub]
  refine h₂.trans_eq ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

end Cartesian.Family
end Kpz.Yangian.Corrected
