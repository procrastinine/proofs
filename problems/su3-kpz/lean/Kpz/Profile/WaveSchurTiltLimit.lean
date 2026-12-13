module

public import Kpz.Profile.WaveSchurTiltRows
public import Kpz.Profile.WavePainleveIdentification
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Local uniform convergence in the offset

A mesh and a nearby offset can approach their limits jointly. Along any
ultrafilter refining this product filter they constitute a new ray. The
normalized scalar solution and pair are unique, so all these rays give
the same limit, including for the rescaled spectral derivatives.
-/

@[expose] public section

noncomputable section

open Real Filter Set
open scoped Topology

namespace Kpz.Profile.Schur

namespace Zoom

variable {ι : Type*} (A : Zoom ι)

def X (y : ℝ) := A.profile (fun i n => (A.grid i).X n (y*(A.grid i).h/2))

def Y (y : ℝ) := A.profile (fun i n => (A.grid i).Y n (y*(A.grid i).h/2))

lemma lax {y : ℝ} (hy : 0 ≤ y) : Painleve.Lax A.Q y (A.X y) (A.Y y) :=
  (Ray.fixed A hy).lax

/-- Continuous convergence along the common filter for the grid. -/
private def Joint (f : ι → ℝ → ℝ) (g : ℝ → ℝ) :=
  ∀ y ∈ Ici (0:ℝ), Tendsto (fun i : ι × ℝ => f i.1 i.2)
    ((A.U : Filter ι) ×ˢ 𝓝[Ici (0:ℝ)] y) (𝓝 (g y))

private lemma passage (s : ℝ) (f : Mesh → ℕ → ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hr : ∀ {B : Zoom (ι × ℝ)} {y : ℝ} (R : Ray B y) {n}, B.Track s n →
      Tendsto (fun i => f (B.grid i) (n i) (R.t i)) B.U
        (𝓝 (F y (B.Q s) (B.D s) (R.U s) (R.V s)))) :
    A.Joint (fun i y => f (A.grid i) (A.atSite s i) (y*(A.grid i).h/2))
      (fun y => F y (A.Q s) (A.D s) (A.X y s) (A.Y y s)) := by
  intro y hy
  rw [Filter.tendsto_iff_ultrafilter]
  intro W hw
  have h₁ : Tendsto (@Prod.fst ι ℝ) W (A.U : Filter ι) :=
    (tendsto_fst (g:=𝓝[Ici (0:ℝ)] y)).mono_left hw
  have h₂ : Tendsto (@Prod.snd ι ℝ) W (𝓝[Ici (0:ℝ)] y) :=
    (tendsto_snd (f:=(A.U : Filter ι))).mono_left hw
  let B : Zoom (ι × ℝ) := ⟨W,fun i => A.grid i.1,A.fine.comp h₁⟩
  let R : Ray B y := {
    t := fun i => max i.2 0*(B.grid i).h/2
    nonneg := fun i => div_nonneg (mul_nonneg (le_max_right _ _) (B.grid i).pos.le) (by norm_num)
    limit := by
      have he := (h₂.mono_right nhdsWithin_le_nhds).max (tendsto_const_nhds (x:=(0:ℝ)))
      rw [max_eq_left hy] at he
      refine he.congr' (.of_forall fun i => ?_)
      have hh := (B.grid i).pos
      unfold Mesh.tilt
      field_simp }
  have hn : B.Track s (fun i => A.atSite s i.1) := (A.atSite_track s).comp h₁
  have hq := B.solution.unique A.solution
  have hv : B.D s = A.D s := by
    have hh := B.first s
    rw [hq] at hh
    exact hh.unique (A.first s)
  have hl := R.lax
  rw [hq] at hl
  obtain ⟨hx,hy'⟩ := hl.unique (A.lax hy) A.solution
  have hh := hr R hn
  rw [hq,hv,hx,hy'] at hh
  apply hh.congr'
  filter_upwards [h₂.eventually self_mem_nhdsWithin] with i hi
  change f (A.grid i.1) _ (max i.2 0*(A.grid i.1).h/2) = _
  rw [max_eq_left hi]

variable {A : Zoom ι} {f : ι → ℝ → ℝ} {g : ℝ → ℝ}

private lemma Joint.point (h : A.Joint f g) {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun i => f i y) A.U (𝓝 (g y)) :=
  (h y hy).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin hy))

private lemma Joint.cont (h : A.Joint f g) : ContinuousOn g (Ici 0) := by
  intro y hy
  rw [ContinuousWithinAt,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨p,hp,r,hr,he⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp (h y hy) (ε/2) (half_pos hε))
  filter_upwards [hr,self_mem_nhdsWithin] with z hz hz'
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply le_of_tendsto ((h.point hz').dist (tendsto_const_nhds (x:=g y)))
  exact hp.mono fun _ hi => (he hi hz).le

private lemma Joint.locally (h : A.Joint f g) :
    TendstoLocallyUniformlyOn f g A.U (Ici 0) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro y hy
  have ht : Tendsto g (𝓝[Ici (0:ℝ)] y) (𝓝 (g y)) := h.cont y hy
  exact ((ht.comp tendsto_snd).prodMk_nhds (h y hy)).mono_right (nhds_le_uniformity _)

variable (A)

private lemma joint_X (s : ℝ) :
    A.Joint (fun i y => (A.grid i).X (A.atSite s i) (y*(A.grid i).h/2))
      (fun y => A.X y s) :=
  A.passage s Mesh.X (fun _ _ _ x _ => x) (fun R _ hn => R.left_limit _ _ hn)

private lemma joint_Y (s : ℝ) :
    A.Joint (fun i y => (A.grid i).Y (A.atSite s i) (y*(A.grid i).h/2))
      (fun y => A.Y y s) :=
  A.passage s Mesh.Y (fun _ _ _ _ z => z) (fun R _ hn => R.right_limit _ _ hn)

lemma continuous_X (s : ℝ) : ContinuousOn (fun y => A.X y s) (Ici 0) :=
  (A.joint_X s).cont

lemma continuous_Y (s : ℝ) : ContinuousOn (fun y => A.Y y s) (Ici 0) :=
  (A.joint_Y s).cont

theorem tilt_X {y : ℝ} (hy : 0 < y) (s : ℝ) :
    HasDerivAt (fun z => A.X z s)
      (((s-y^2+2*A.Q s^2)*A.X y s - 2*(y*A.Q s + A.D s)*A.Y y s)/2) y := by
  have ht := A.passage s Mesh.dX
    (fun z q v u w => ((s-z^2+2*q^2)*u-2*(z*q+v)*w)/2)
    (fun R _ hn => R.forward_limit hn)
  exact hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_Ioi
    (ht.locally.mono Ioi_subset_Ici_self)
    (.of_forall fun i z _ => (A.grid i).derivative_X (A.atSite s i) z)
    (fun _ hz => (A.joint_X s).point (le_of_lt hz)) hy

theorem tilt_Y {y : ℝ} (hy : 0 < y) (s : ℝ) :
    HasDerivAt (fun z => A.Y z s)
      ((2*(A.D s-y*A.Q s)*A.X y s - (s-y^2+2*A.Q s^2)*A.Y y s)/2) y := by
  have ht := A.passage s Mesh.dY
    (fun z q v u w => (2*(v-z*q)*u-(s-z^2+2*q^2)*w)/2)
    (fun R _ hn => R.backward_limit hn)
  exact hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_Ioi
    (ht.locally.mono Ioi_subset_Ici_self)
    (.of_forall fun i z _ => (A.grid i).derivative_Y (A.atSite s i) z)
    (fun _ hz => (A.joint_Y s).point (le_of_lt hz)) hy

theorem primitive {y : ℝ} (hy : 0 ≤ y) : Painleve.Cumulative (A.X y) (A.Y y) y
    (fun s => (s-y^2+2*A.Q s^2)*A.X y s*A.Y y s - A.D s*(A.X y s^2 + A.Y y s^2) +
      y*A.Q s*(A.X y s^2 - A.Y y s^2)) := by
  have hh := (Ray.fixed A hy).cumulative
  rw [funext (Ray.fixed A hy).primitive_formula] at hh
  exact hh

end Zoom

end Kpz.Profile.Schur
