module

public import Quench.Three.Fusion.Static
public import Quench.Three.Fusion.FarFrame

/-!
# Passing from far-end representatives to an exact finite scalar

Only the representing complex numbers need converge. Equality of
residue classes on the sequence then gives the exact identity at a
fixed regular segment of that ring.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Contour Inversion Complex

namespace Frame

variable {n : ℕ} {L : Level n} {β : Bulk ell} {z t : ℂ} (D : Frame)

variable {ι : Type*} {l : Filter ι} {f g : ι → ℂ} {x : ℂ}

theorem li_limit (h : Tendsto f l (𝓝 x)) (hx : x.re < 1) :
    Tendsto (fun i => li (f i)) l (𝓝 (li x)) :=
  (li_analytic x hx).continuousAt.tendsto.comp h

theorem complement_limit (h : Tendsto f l (𝓝 x)) (hx : x.re < 1) :
    Tendsto (fun i => log (1-f i)) l (𝓝 (log (1-x))) :=
  ((tendsto_const_nhds (x := (1:ℂ))).sub h).clog (left_slit hx)

theorem eventual_left (h : Tendsto f l (𝓝 x)) (hx : x.re < 1) :
    ∀ᶠ i in l, (f i).re < 1 :=
  (continuous_re.continuousAt.tendsto.comp h).eventually (gt_mem_nhds hx)

theorem eventual_right (h : Tendsto f l (𝓝 x)) (hx : 0 < x.re) :
    ∀ᶠ i in l, 0 < (f i).re :=
  (continuous_re.continuousAt.tendsto.comp h).eventually (lt_mem_nhds hx)

theorem small_principal (h : Tendsto f l (𝓝 0)) :
    ∀ᶠ i in l, log (exp (f i)) = f i := by
  have hi := continuous_im.continuousAt.tendsto.comp h
  filter_upwards [hi.eventually (lt_mem_nhds (by simpa using Real.pi_pos :
      -Real.pi < (0:ℂ).im)),hi.eventually (gt_mem_nhds Real.pi_pos)] with i h₁ h₂
  exact log_exp h₁ h₂.le

theorem core_limit {Y Z A C S : ι → ℂ} {y z a c s : ℂ}
    (hy : Tendsto Y l (𝓝 y)) (hz : Tendsto Z l (𝓝 z))
    (ha : Tendsto A l (𝓝 a)) (hc : Tendsto C l (𝓝 c)) (hs : Tendsto S l (𝓝 s))
    (hy' : y.re < 1) (hz' : z.re < 1) :
    Tendsto (fun i => core (Y i) (Z i) (A i) (C i) (S i)) l (𝓝 (core y z a c s)) :=
  (((li_limit hy hy').sub ((complement_limit hy hy').mul hc)).add
    (li_limit hz hz')).add ((hs.sub (complement_limit hz hz')).mul ha)

theorem upper_point : Tendsto Factor.point atTop upper := axis_upper

theorem pair_limit {f : ℂ → ℂ} (h : Tendsto f upper (𝓝 x)) :
    Tendsto (fun y => pair f (Factor.point y)) atTop (𝓝 (x+x)) := by
  have hm := h.comp (upper_shift upper_point (-(1/2)))
  have hp := h.comp (upper_shift upper_point (1/2))
  simpa only [Function.comp_def,← sub_eq_add_neg,pair] using hm.add hp

theorem pair_decay {f g : ℂ → ℂ} (h : QuadraticGrowth f) (h' : WeightedDecay g) :
    Tendsto (fun y => pair f (Factor.point y) * g (Factor.point y)) atTop (𝓝 0) := by
  have hm := h.times_decay h' upper_point (upper_shift upper_point (-(1/2)))
    (Eventually.of_forall fun _ => by norm_num [strip])
  have hp := h.times_decay h' upper_point (upper_shift upper_point (1/2))
    (Eventually.of_forall fun _ => by norm_num [strip])
  simpa only [pair,add_mul,sub_eq_add_neg,add_zero] using hm.add hp

variable {D} {E : Frame}

theorem Far.drive (h : D.Far L β) : AtInfinity D.u 0 := by
  rw [h.u]
  exact driveLog_atInfinity _

theorem Along.at_far (h : D.Along L β t) (h' : E.Far L β) (hn : 0 < n)
    (ht : t.re = 0) (ht' : 0 < t.im)
    {F : ℝ → ℂ} {x : ℂ} (hf : Tendsto F atTop (𝓝 x))
    (hv : ∀ᶠ y in atTop, E.scalar L (Factor.point y) = res (F y)) :
    D.scalar L t = res x := by
  obtain ⟨c,hc⟩ := res_surjective (D.scalar L t)
  rw [← hc]
  refine res_limit tendsto_const_nhds hf ?_
  filter_upwards [h'.along,hv,eventually_ge_atTop t.im] with y hy heq hle
  rw [hc,h.equal hy hn ht ht' (Factor.point_re _) (by simpa using hle)]
  exact heq

end Frame

end Quench.Potts.Three.Spectral
end
