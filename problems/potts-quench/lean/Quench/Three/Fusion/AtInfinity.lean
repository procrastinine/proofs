module

public import Quench.Three.Fusion.Infinity
public import Quench.Three.Contour.Lifts

/-!
# Analyticity at the upper end in the radial variable

If an eigenvalue is analytic at the added point, its derivative in
the original variable and the error from its limit both decay after
multiplication by the square of the height.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Complex Contour

def AtInfinity (f : ℂ → ℂ) (a : ℂ) :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = a ∧ ∀ᶠ t in upper, f t = g (radial t)

namespace AtInfinity

variable {f g : ℂ → ℂ} {a b : ℂ}

theorem radial_coord : AtInfinity radial 0 :=
  ⟨id,analyticAt_id,rfl,Eventually.of_forall fun _ => rfl⟩

theorem mode_coord : AtInfinity mode 0 :=
  ⟨fun x => x^3,analyticAt_id.pow _,by norm_num,Eventually.of_forall fun t => (radial_cube t).symm⟩

theorem limit (h : AtInfinity f a) : Tendsto f upper (𝓝 a) := by
  obtain ⟨g,hg,rfl,h⟩ := h
  exact (hg.continuousAt.tendsto.comp upper_radial).congr' (h.mono fun _ h => h.symm)

theorem analytic (h : AtInfinity f a) : ∀ᶠ t in upper, AnalyticAt ℂ f t := by
  obtain ⟨g,hg,_,h⟩ := h
  filter_upwards [upper_radial.eventually hg.eventually_analyticAt,upper_local h] with t ht he
  have hd : Differentiable ℂ radial := fun w => (radial_diff w).differentiableAt
  exact (ht.comp (f := radial) (hd.analyticAt t)).congr (he.mono fun _ h => h.symm)

theorem comp (h : AtInfinity f a) {k : ℂ → ℂ} (hk : AnalyticAt ℂ k a) :
    AtInfinity (fun t => k (f t)) (k a) := by
  obtain ⟨g,hg,rfl,h⟩ := h
  exact ⟨_,hk.comp (f := g) hg,rfl,h.mono fun _ hw => congrArg k hw⟩

theorem neg (h : AtInfinity f a) : AtInfinity (fun t => -f t) (-a) :=
  h.comp (k := fun w => -w) analyticAt_id.neg

theorem add (hf : AtInfinity f a) (hg : AtInfinity g b) :
    AtInfinity (fun t => f t + g t) (a+b) := by
  obtain ⟨p,hp,rfl,h⟩ := hf
  obtain ⟨q,hq,rfl,h'⟩ := hg
  exact ⟨_,hp.add hq,rfl,(h.and h').mono fun _ hw => congrArg₂ (·+·) hw.1 hw.2⟩

theorem sub (hf : AtInfinity f a) (hg : AtInfinity g b) :
    AtInfinity (fun t => f t - g t) (a-b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : AtInfinity f a) (hg : AtInfinity g b) :
    AtInfinity (fun t => f t * g t) (a*b) := by
  obtain ⟨p,hp,rfl,h⟩ := hf
  obtain ⟨q,hq,rfl,h'⟩ := hg
  exact ⟨_,hp.mul hq,rfl,(h.and h').mono fun _ hw => congrArg₂ (·*·) hw.1 hw.2⟩

theorem const (a : ℂ) : AtInfinity (fun _ => a) a :=
  ⟨_,analyticAt_const,rfl,Eventually.of_forall fun _ => rfl⟩

theorem decay (h : AtInfinity f 0) : WeightedDecay f := by
  obtain ⟨g,hg,h₀,he⟩ := h
  have ht := (hg.dslope 0).continuousAt.tendsto.comp upper_radial
  refine (radial_decay.mul ht).congr ?_
  filter_upwards [he] with t h
  rw [h,Function.comp_apply,dslope_of_ne _ (radial_ne t),slope_def_field,h₀,sub_zero,sub_zero,
    mul_div_cancel₀ _ (radial_ne t)]

theorem deriv_decay (h : AtInfinity f a) : WeightedDecay (deriv f) := by
  obtain ⟨g,hg,_,he⟩ := h
  have ht := hg.deriv.continuousAt.tendsto.comp upper_radial
  refine (radial_decay.mul (ht.mul_const (frequency/3))).congr ?_
  filter_upwards [upper_radial.eventually hg.eventually_analyticAt,upper_local he] with t ha hb
  have hd := (ha.differentiableAt.hasDerivAt.comp t (radial_diff t)).congr_of_eventuallyEq
    (f₁ := f) hb
  rw [hd.deriv,Function.comp_apply]
  ring

theorem log (h : AtInfinity f a) (ha : a ∈ slitPlane) :
    AtInfinity (fun t => Complex.log (f t)) (Complex.log a) :=
  h.comp (k := Complex.log) (analyticAt_id.clog ha)

theorem log_lifts (h : AtInfinity f a) (ha : a ∈ slitPlane) :
    ∀ᶠ t in upper, LogAt f (fun w => Complex.log (f w)) t := by
  filter_upwards [h.analytic,h.limit.eventually (isOpen_slitPlane.mem_nhds ha)] with t hf hx
  exact LogAt.principal hf hx

end AtInfinity

end Quench.Potts.Three.Spectral
end
