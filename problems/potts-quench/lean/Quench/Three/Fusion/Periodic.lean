module

public import Quench.Three.Fusion.Cut
public import Mathlib.Analysis.Complex.Liouville

/-!
# Bounded holomorphic functions with matching vertical edges

Equality of the edge values makes the germs agree. Repeating a
closed vertical strip therefore defines a bounded entire function.
Liouville's theorem gives constancy without dividing by interior
values or excluding any zero.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Metric Set

def wrap (a p : ℝ) (z : ℂ) := z - (⌊(z.re-a)/p⌋ : ℂ) * p

variable {a p M : ℝ} {z : ℂ} {f : ℂ → ℂ}

theorem wrap_mem (hp : 0 < p) (z : ℂ) : (wrap a p z).re ∈ Ico a (a+p) := by
  have hl := (le_div_iff₀ hp).mp (Int.floor_le ((z.re-a)/p))
  have hr := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one ((z.re-a)/p))
  simp only [wrap, Complex.sub_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Set.mem_Ico]
  constructor <;> linarith

theorem wrap_eq (hp : 0 < p) (hz : z.re ∈ Ico a (a+p)) : wrap a p z = z := by
  have h : ⌊(z.re-a)/p⌋ = 0 := Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg (sub_nonneg.mpr hz.1) hp.le,(div_lt_one hp).mpr (by linarith [hz.2])⟩
  simp [wrap,h]

theorem wrap_sub (hp : 0 < p) (z : ℂ) (k : ℤ) :
    wrap a p (z - k*p) = wrap a p z := by
  have he : ((z - (k:ℂ)*p).re-a)/p = (z.re-a)/p - k := by
    simp
    field_simp
    ring
  rw [wrap, wrap, he, Int.floor_sub_intCast, Int.cast_sub]
  ring

theorem wrap_add (hp : 0 < p) (z : ℂ) : wrap a p (z+p) = wrap a p z := by
  simpa using wrap_sub (a := a) hp z (-1)

theorem wrapped_germ (hp : 0 < p)
    (hf : ∀ z : ℂ, z.re ∈ Icc a (a+p) → AnalyticAt ℂ f z)
    (he : ∀ z : ℂ, z.re = a → f z = f (z+p)) (hz : z.re ∈ Ico a (a+p)) :
    f ∘ wrap a p =ᶠ[𝓝 z] f := by
  have hr := Complex.continuous_re.continuousAt.eventually (gt_mem_nhds hz.2)
  rcases hz.1.eq_or_lt with h | h
  · have hs : (z+p).re ∈ Icc a (a+p) := by simp [← h, hp.le]
    have hg := germ_on_line (g := fun w => f (w+p)) h.symm (hf z ⟨hz.1,hz.2.le⟩)
      ((hf _ hs).comp (f := fun w : ℂ => w+p)
        ((show Differentiable ℂ (fun w : ℂ => w+p) by fun_prop).analyticAt z)) he
    have hl : a-p < z.re := by linarith
    filter_upwards [hr, hg, Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hl)]
      with w hw hg' hl'
    change a-p < w.re at hl'
    change f (wrap a p w) = f w
    rcases le_or_gt a w.re with h₁ | h₁
    · rw [wrap_eq hp ⟨h₁,hw⟩]
    have hw' : (w+p).re ∈ Ico a (a+p) := by
      rw [Complex.add_re,Complex.ofReal_re]
      constructor <;> linarith
    rw [← wrap_add hp, wrap_eq hp hw']
    exact hg'.symm
  filter_upwards [hr,Complex.continuous_re.continuousAt.eventually (lt_mem_nhds h)]
    with w hw hl
  exact congrArg f (wrap_eq hp ⟨le_of_lt hl,hw⟩)

theorem periodic_constant (hp : 0 < p)
    (hf : ∀ z : ℂ, z.re ∈ Icc a (a+p) → AnalyticAt ℂ f z)
    (he : ∀ z : ℂ, z.re = a → f z = f (z+p))
    (hb : ∀ z : ℂ, z.re ∈ Icc a (a+p) → ‖f z‖ ≤ M) :
    ∃ c, ∀ z : ℂ, z.re ∈ Ico a (a+p) → f z = c := by
  let F := f ∘ wrap a p
  have hd : Differentiable ℂ F := by
    intro z
    let k := ⌊(z.re-a)/p⌋
    have hw := wrap_mem (a := a) hp z
    have h := ((hf _ ⟨hw.1,hw.2.le⟩).congr (wrapped_germ hp hf he hw).symm).differentiableAt
    have hc : DifferentiableAt ℂ (F ∘ fun w => w - (k:ℂ)*p) z :=
      h.comp z (f := fun w => w - (k:ℂ)*p) (by fun_prop)
    exact hc.congr_of_eventuallyEq (Eventually.of_forall fun w =>
      congrArg f (wrap_sub (a := a) hp w k).symm)
  have hF : Bornology.IsBounded (range F) := by
    refine (isBounded_iff_subset_closedBall 0).mpr ⟨M,?_⟩
    rintro _ ⟨z,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    have hw := wrap_mem (a := a) hp z
    exact hb _ ⟨hw.1,hw.2.le⟩
  obtain ⟨c,hc⟩ := hd.exists_const_forall_eq_of_bounded hF
  exact ⟨c,fun z hz => (congrArg f (wrap_eq hp hz)).symm.trans (hc z)⟩

end Quench.Potts.Three.Spectral
end
