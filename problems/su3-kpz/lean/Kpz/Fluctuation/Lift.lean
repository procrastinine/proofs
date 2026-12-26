import Kpz.Fluctuation.LimitSpace

/-!
# Isometries induced by microscopic evolution

An isometry at each scale which preserves strong convergence
determines an isometry of the limiting space. Identities of such maps
can be checked on sequences.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

variable {T S : ℕ → Hs d →L[ℂ] Hs d}

def Propagates.onStream (h : Propagates T) : streams d →ₗ[ℂ] Space d where
  toFun x := (h (X:=x.val) x.property).vec
  map_add' x y := by
    refine (Strong.vec_congr _ ((h x.property).add (h y.property)) (fun N => ?_)).trans
      (Strong.vec_add _ _)
    exact map_add (T N) (x.val N) (y.val N)
  map_smul' c x := by
    refine (Strong.vec_congr _ ((h x.property).smul c) (fun N => ?_)).trans
      (Strong.vec_smul _ _)
    exact map_smul (T N) c (x.val N)

def Isometric (T : ℕ → Hs d →L[ℂ] Hs d) : Prop :=
  ∀ N x, ‖T N x‖ = ‖x‖

lemma Propagates.iso_norm (h : Propagates T) (hi : Isometric T) (x : streams d) :
    ‖h.onStream x‖ = ‖includeStream d x‖ := by
  have hx : Strong x.val := x.property
  exact tendsto_nhds_unique ((h hx).vec_norm.congr fun N => hi N _) hx.vec_norm

def Propagates.lift (h : Propagates T) (hi : Isometric T) : Space d →ₗᵢ[ℂ] Space d :=
  h.onStream.extendOfIsometry (stream_dense d) (h.iso_norm hi)

theorem Propagates.lift_vec (h : Propagates T) (hi : Isometric T) (hx : Strong X) :
    h.lift hi hx.vec = (h hx).vec := by
  exact h.onStream.extendOfIsometry_eq (stream_dense d) (h.iso_norm hi) ⟨X,hx⟩

lemma space_ext {E : Type*} [TopologicalSpace E] [T2Space E] {f g : Space d → E}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ {X : ℕ → Hs d} (hx : Strong X), f hx.vec = g hx.vec) (x : Space d) :
    f x = g x :=
  DenseRange.induction_on (stream_dense d) x (isClosed_eq hf hg)
    (fun y => h (X:=y.val) y.property)

lemma Propagates.lift_commute (h : Propagates T) (hi : Isometric T)
    (g : Propagates S) (gi : Isometric S) (hc : ∀ N x, T N (S N x) = S N (T N x))
    (x : Space d) : h.lift hi (g.lift gi x) = g.lift gi (h.lift hi x) := by
  refine space_ext ((h.lift hi).continuous.comp (g.lift gi).continuous)
    ((g.lift gi).continuous.comp (h.lift hi).continuous) ?_ x
  intro X hx
  simp only [Function.comp_apply,Propagates.lift_vec]
  exact Strong.vec_congr _ _ fun N => hc N _

lemma physical_iso (d : ℕ) [NeZero d] (t : ℝ) : Isometric (physical d t) := scaled_norm t

def evolution (hd : 2 ≤ d) (t : ℝ) : Space d →ₗᵢ[ℂ] Space d :=
  Propagates.lift (physical_strong hd t) (physical_iso d t)

lemma evolution_vec (hd : 2 ≤ d) (t : ℝ) (hx : Strong X) :
    evolution hd t hx.vec = (physical_strong hd t hx).vec :=
  Propagates.lift_vec (physical_strong hd t) (physical_iso d t) hx

theorem evolution_varying (hd : 2 ≤ d) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t))
    (hx : Strong X) : (time_propagates hd hs hx).vec = evolution hd t hx.vec := by
  rw [evolution_vec]
  exact (Strong.vec_eq _ _).mpr (time_independent hd hs tendsto_const_nhds hx)

theorem evolution_add (hd : 2 ≤ d) (s t : ℝ) (x : Space d) :
    evolution hd (s+t) x = evolution hd s (evolution hd t x) := by
  refine space_ext (evolution hd (s+t)).continuous
    ((evolution hd s).continuous.comp (evolution hd t).continuous) ?_ x
  intro X hx
  simp only [Function.comp_apply,evolution_vec]
  exact Strong.vec_congr _ _ fun N => scaled_add _ _ N _

theorem evolution_zero (hd : 2 ≤ d) (x : Space d) : evolution hd 0 x = x := by
  refine space_ext (evolution hd 0).continuous continuous_id ?_ x
  intro X hx
  rw [evolution_vec]
  refine Strong.vec_congr _ _ fun N => ?_
  rw [physical,mul_zero,(swapBond d).U_zero]

def flow (hd : 2 ≤ d) (t : ℝ) : Space d ≃ₗᵢ[ℂ] Space d :=
  LinearIsometryEquiv.ofSurjective (evolution hd t) (fun x =>
    ⟨evolution hd (-t) x,by rw [← evolution_add,add_neg_cancel,evolution_zero]⟩)

lemma flow_apply (hd : 2 ≤ d) (t : ℝ) (x : Space d) :
    flow hd t x = evolution hd t x := rfl

end Kpz.Fluctuation
