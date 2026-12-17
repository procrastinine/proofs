import Kpz.ModeExclusion.PulseAction

/-!
# A unitary row preserves the trace pairing of arbitrary spin vectors

The conditional expectations on a finite window are rarely
multiplicative. Their error tends to zero for each pair of local
inputs because the limiting row preserves the tracial Hilbert norm.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Rows Kpz.Setting Kpz.Lax Kpz.ThermalState
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid Kpz.Profile.Cut
open scoped Matrix.Norms.L2Operator InnerProductSpace
namespace Kpz.ModeExclusion.Quantum
variable {d L m : ℕ} [NeZero d] {x y z : Hs d} {K : ℝ}
open Kpz.CurrentBound Kpz.Rows.Gate Kpz.Rows.Finite Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalCurrent (norm_spin norm_register)
open Kpz.ThermalTransport (sweep_norm sweep_op)
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (G : Gate ι d)

lemma pair_tendsto {α : Type*} {l : Filter α} {f g : α → Hs d}
    (hx : Tendsto f l (𝓝 x)) (hy : Tendsto g l (𝓝 y)) :
    Tendsto (fun n => pair d (f n) (g n)) l (𝓝 (pair d x y)) := by
  have hp : Continuous (fun p : Hs d × Hs d => pair d p.1 p.2) :=
    ((pair d).continuous.comp continuous_fst).clm_apply continuous_snd
  have hh := (hp.tendsto (x,y)).comp (hx.prodMk_nhds hy)
  simpa only [Function.comp_def] using hh

lemma pair_criterion {f g : ℕ → Hs d} {h : ℕ → TraceSpace d}
    (hx : Tendsto f atTop (𝓝 x)) (hy : Tendsto g atTop (𝓝 y))
    (hz : Tendsto h atTop (𝓝 (observe d z)))
    (he : Tendsto (fun i => ‖h i - pair d (f i) (g i)‖) atTop (𝓝 0)) :
    observe d z = pair d x y := by
  have hp := (hz.sub (pair_tendsto hx hy)).norm
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique hp he))

namespace Regular

variable {T : Hs d →L[ℂ] Hs d}

/-- Multiplicativity interpreted against bounded tests. -/
def Multiplicative (h : Regular T) : Prop :=
  ∀ x y : Hs d, h.act (pair d x y) = pair d (T x) (T y)

theorem of_local (h : Regular T)
    (hf : ∀ (a : ℤ) (r : ℕ) (X Y : Obs d r),
      observe d (T (emb a r (X*Y))) = pair d (T (emb a r X)) (T (emb a r Y))) :
    h.Multiplicative := by
  intro x y
  have hp := Factors.integral_window x y
  apply tendsto_nhds_unique ((h.act.continuous.tendsto _).comp hp)
  have hx := (T.continuous.tendsto _).comp (Factors.limit_left x y)
  have hy := (T.continuous.tendsto _).comp (Factors.limit_right x y)
  exact (pair_tendsto hx hy).congr fun n => by
    simp only [Function.comp_apply,act_observe]
    exact (hf _ _ _ _).symm

theorem Multiplicative.flip {h : Regular T} (hm : h.Multiplicative) : h.flip.Multiplicative := by
  intro x y
  have he := congrArg h.flip.act (hm (star T x) (star T y))
  rw [h.right_inv,h.right_inv] at he
  refine he.symm.trans ?_
  ext1 z
  rw [act_apply,act_apply]
  congr 1
  exact Subtype.ext (show star T (star (star T) z.val) = z.val by rw [star_star,h.left_inv])

end Regular

private def box (n : ℕ) (x : Hs d) := toMat (-(n:ℤ)) (2*n+1) x

private def trunc (n : ℕ) (x : Hs d) := EL (Iv (-(n:ℤ)) (2*n+1)) x

private lemma box_row (a : ℤ) (X : Obs d L) :
    ∀ᶠ n in atTop,
      trunc n (G.Trow (emb a L X)) =
        emb (-(n:ℤ)) (2*n+1) (G.TcU (box n (emb a L X))) := by
  filter_upwards [eventually_ge_atTop (a.natAbs + L)] with n hn
  apply G.EL_Trow
  exact HL_mono ((Iv_subset_Iic a L).trans (Set.Iic_subset_Iic.mpr (by omega))) (emb_mem _ _)

theorem row_multiplicative (h : Regular G.Trow) : h.Multiplicative := by
  refine h.of_local (fun a r X Y => ?_)
  let F : Factors d := ⟨a,r,X,Y⟩
  have hx := tendsto_EL_box (G.Trow F.left)
  have hy := tendsto_EL_box (G.Trow F.right)
  have hz := (observe d).continuous.continuousAt.tendsto.comp (tendsto_EL_box (G.Trow F.product))
  refine pair_criterion hx hy hz ?_
  have hp : Tendsto (fun i => rowLoss G (box i F.right)) atTop (𝓝 0) := by
    apply rowLoss_limit G (z := fun i => -(i:ℤ)) (x := F.right) (y := G.Trow F.right)
      _ (hy.congr' (box_row G a Y)) (h.norm_eq F.right)
    simpa only [box,emb_toMat,F,Factors.right] using tendsto_EL_box F.right
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    _ (show Tendsto (fun i => ‖X‖ * rowLoss G (box i F.right)) atTop (𝓝 0)
      by simpa only [mul_zero] using hp.const_mul ‖X‖)
  filter_upwards [box_row G a X,box_row G a Y,box_row G a (X*Y),
    F.eventually_fixed] with n h₁ h₂ h₃ he
  change ‖observe d (trunc n (G.Trow (emb a r (X*Y)))) -
    pair d (trunc n (G.Trow (emb a r X))) (trunc n (G.Trow (emb a r Y)))‖ ≤ _
  have e : box n (emb a r (X*Y)) = box n (emb a r X) * box n (emb a r Y) := by
    have g : emb (-(n:ℤ)) (2*n+1) (box n (emb a r X) * box n (emb a r Y)) =
        emb a r (X*Y) := he.2.2.1
    unfold box at g ⊢
    rw [←g,toMat_emb]
  rw [h₁,h₂,h₃,e,pair_emb,←map_sub]
  exact (observe_norm _).trans ((channel_defect _ _ _ _).trans
    (mul_le_mul_of_nonneg_right he.2.2.2.1 (normalizedHS_nonneg _)))

end Kpz.ModeExclusion.Quantum
