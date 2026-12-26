import Kpz.Fluctuation.ContinuumRow

/-!
# Substitutions on the Gaussian field

An invertible isometry on the chain can be tested in both directions
using the same finite comparisons. This gives substitutions for the
rows, translations and simultaneous colour rotations.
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

open MeasureTheory Kpz.Profile.Gauge Kpz.Profile.Gauge.Shear Contact Contact.Scales Optical Scatter.Cell
variable {m : ℕ} {S : Kpz.LaxFamily.Setting m d}
  (hS : IsDefiningSU S) {s k' : ℕ → ℕ} {u z : ℕ → ℝ} {r v ε : ℝ}

variable {T R' : ℕ → Hs d →L[ℂ] Hs d}

def Comparison.reverse (c : Comparison d n) : Comparison d n :=
  {c with source := c.target, target := c.source}

lemma Realized.inverse {A B : Hs d →L[ℂ] Hs d}
    (h : Realized A) (hi : ∀ x, A (B x) = x) : Realized B := by
  refine ⟨fun x => by rw [← h.iso (B x),hi],fun a n => ?_⟩
  obtain ⟨c,hc⟩ := h.compare a n
  refine ⟨fun j => (c j).reverse,fun X Y => ?_⟩
  rw [← h.iso (B _ - _),map_sub,hi,norm_sub_rev]
  exact (hc Y X).congr fun j => normalizedHS_sub_rev _ _

def pairedAction (h : Propagates T) (hr : ∀ N, Realized (T N))
    (g : Propagates R') (hi : ∀ N x, T N (R' N x) = x) : Space d ≃ₗᵢ[ℂ] Space d :=
  LinearIsometryEquiv.ofSurjective (Propagates.lift h (fun N => (hr N).iso)) (by
    intro x
    obtain ⟨X,hx,rfl⟩ := representative x
    refine ⟨(g hx).vec,(Propagates.lift_vec h (fun N => (hr N).iso) (g hx)).trans ?_⟩
    exact Strong.vec_congr _ _ fun N => hi N _)

theorem paired_substitutes (h : Propagates T) (hr : ∀ N, Realized (T N))
    (g : Propagates R') (hi : ∀ N x, T N (R' N x) = x) :
    Substitutes (pairedAction h hr g hi) := by
  refine substitutes hr ?_ (S:=R') (fun N => (hr N).inverse (hi N)) ?_
  · intro X hx
    exact ⟨h hx,(Propagates.lift_vec h (fun N => (hr N).iso) hx).symm⟩
  · intro X hx
    refine ⟨g hx,((pairedAction h hr g hi).symm_apply_eq.mpr ?_).symm⟩
    exact ((Propagates.lift_vec h (fun N => (hr N).iso) (g hx)).trans
      (Strong.vec_congr _ hx fun N => hi N _)).symm

def shiftBox (d : ℕ) [NeZero d] (a b : ℤ) (n : ℕ) : Comparison d n where
  space := Cfg d (a.natAbs + n)
  finite := inferInstance
  dec := inferInstance
  inhabited := inferInstance
  source := padStar (o:=a.toNat) (by omega) (b + min a 0)
  target := padStar (o:=(-a).toNat) (by omega) (b + min a 0)

theorem shift_realized (d : ℕ) [NeZero d] (a : ℤ) : Realized (ShL (d:=d) a) := by
  refine ⟨(Sh a).norm_map,fun b n => ⟨fun _ => shiftBox d a b n,fun X Y => ?_⟩⟩
  suffices (shiftBox d a b n).gap X Y = ‖ShL a (emb b n X)-emb b n Y‖ by
    rw [← this]
    exact tendsto_const_nhds
  have hx : a.toNat+n ≤ a.natAbs+n := by omega
  have hy : (-a).toNat+n ≤ a.natAbs+n := by omega
  change normalizedHS (padStar hx (b+min a 0) X - padStar hy (b+min a 0) Y) = _
  rw [normalizedHS_eq_nrmA,← norm_emb (b + min a 0),emb_sub,ShL_apply,Sh_emb]
  simp only [padStar_apply,emb_padL hx,emb_padL hy]
  rw [show b + min a 0 + (a.toNat:ℤ) = b+a by omega,
    show b + min a 0 + ((-a).toNat:ℤ) = b by omega]

theorem shift_action (hb : Located b) :
    ∃ V : Space d ≃ₗᵢ[ℂ] Space d, Substitutes V ∧ ∀ x, V x = shift d hb x := by
  have hn := (located_const 0).sub hb
  refine ⟨_,paired_substitutes (shift_strong d hb) (fun N => shift_realized d (b N))
    (shift_strong d hn) (fun N x => ?_),fun _ => rfl⟩
  rw [ShL_apply,ShL_apply,Sh_add,zero_sub,add_neg_cancel,Sh_zero]

theorem rotation_action {G : Mat (Fin d)} (hG : G * Gᴴ = 1) :
    ∃ V : Space d ≃ₗᵢ[ℂ] Space d, Substitutes V ∧ ∀ x, V x = rotation hG x := by
  exact ⟨_,paired_substitutes (rotation_strong hG) (fun _ => rotation_realized hG)
    (rotation_strong (unit_inv hG)) (fun _ => Gam_Gam_inv hG),fun _ => rfl⟩

lemma micro_realized (i : Fin (d-1)) (j : ℕ) (w : ℝ) :
    Realized (microRow hS i true j w) := by
  obtain ⟨α,_,_,_,G,_,hG⟩ := rectangularRows_real S hS (i,j)
  change Realized (rectangularRows S hS (i,j) w)
  rw [(hG w).1]
  exact row_realized (G w) (ContinuousLinearMap.norm_map_of_mem_unitary (hG w).2.tracial)

theorem row_action (i : Fin (d-1)) (h : Scaling (fun N => s N + 1) u r v) :
    ∃ V : Space d ≃ₗᵢ[ℂ] Space d, Substitutes V ∧ (∀ x, V x = rowLimit hS i true h x) ∧
      ∀ x, V.symm x = rowLimit hS i false h x := by
  have hi (N) (x : Hs d) : microRow hS i true (s N) (u N)
      (microRow hS i false (s N) (u N) x) = x :=
    DFunLike.congr_fun (micro_unitary hS i true (s N) (u N)).2 x
  refine ⟨_,paired_substitutes (oriented_strong hS i true h)
    (fun N => micro_realized hS i (s N) (u N)) (oriented_strong hS i false h) hi,
    fun _ => rfl,fun x => ?_⟩
  rw [LinearIsometryEquiv.symm_apply_eq]
  exact (rowLimit_inverse hS i false h x).symm


def reversal (d : ℕ) [NeZero d] : Space d →ₗᵢ[ℂ] Space d :=
  Propagates.lift reflection_strong (fun _ => (reflection_realized (d:=d)).iso)

lemma reversal_vec (hx : Strong X) :
    reversal d hx.vec = (reflection_strong hx).vec :=
  Propagates.lift_vec reflection_strong (fun _ => reflection_realized.iso) hx

theorem row_reversal (i : Fin (d-1)) (h : Scaling (fun N => s N + 1) u r v)
    (x : Space d) : rowLimit hS i false h x =
      reversal d (rowLimit hS i true h.negative (reversal d x)) := by
  obtain ⟨X,hx,rfl⟩ := representative x
  rw [rowLimit_vec,reversal_vec,rowLimit_vec,reversal_vec]
  refine Strong.vec_congr _ _ fun N => ?_
  let R := exteriorRectangle (row_height (d:=d) (i,s N)) (s N+1)
  let G := R.realGate S hS (row_height (i,s N)) (Nat.succ_pos _) (u N)
  let H := R.realGate S hS (row_height (i,s N)) (Nat.succ_pos _) (-u N)
  have hg : G.Rᴴ = -H.R := gate_inverse_formula _ _ _ _ _
  change G.TrowA (X N) = Rf (H.Trow (Rf (X N)))
  rw [← reverse_row hg,Rf_Rf]

open MeasureTheory

theorem Substitutes.commute {V W : Space d ≃ₗᵢ[ℂ] Space d}
    (hv : Substitutes V) (hw : Substitutes W)
    (hc : ∀ x, V (W x) = W (V x)) (ω : Points d) :
    hv.transform (hw.transform ω) = hw.transform (hv.transform ω) := by
  have hi (x) : V.symm (W.symm x) = W.symm (V.symm x) := by
    apply V.injective
    apply W.injective
    rw [V.apply_symm_apply,W.apply_symm_apply,← hc,W.apply_symm_apply,V.apply_symm_apply]
  apply points_ext
  intro A
  have he : hw.action (hv.action A) = hv.action (hw.action A) := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    simp only [Substitutes.action_apply,hc,hi]
  exact congrArg (fun B => symbol d B ω) he

theorem space_time_action (hd : 2 ≤ d) {A : Space d →ₗᵢ[ℂ] Space d}
    (ha : ∃ V : Space d ≃ₗᵢ[ℂ] Space d, Substitutes V ∧ ∀ x, V x = A x)
    (hc : ∀ t x, A (flow hd t x) = flow hd t (A x)) :
    ∃ σ : Points d ≃ₜ Points d, MeasurePreserving σ (fieldLaw d) (fieldLaw d) ∧
      (∀ x, ⇑(random d (A x)) =ᵐ[fieldLaw d] fun ω => random d x (σ ω)) ∧
      ∀ t ω, σ (fieldTime hd t ω) = fieldTime hd t (σ ω) := by
  obtain ⟨V,hv,he⟩ := ha
  refine ⟨hv.transform,hv.preserving,fun x => ?_,fun t =>
    hv.commute (flow_substitutes hd t) (fun x => ?_)⟩
  · rw [← he]
    exact hv.substitute_ae x
  · rw [he,he,hc]


end Kpz.Fluctuation
