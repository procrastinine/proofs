import Kpz.ModeExclusion.PulseCovariant
import Kpz.ThermalState.RealLayers
import Kpz.Setting.OpenChain

/-!
# Real time acting on the space of trace tests

The finite-box conjugations preserve bounded observables and products.
Taking limits in Hilbert norm proves both assertions for an arbitrary
bond on the infinite chain, with products tested against the unit ball.
-/
noncomputable section

open Matrix Finset Filter Topology Kpz.Rows Kpz.Setting Kpz.Lax Kpz.ThermalState
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Cut
open scoped Matrix.Norms.L2Operator InnerProductSpace
namespace Kpz.ModeExclusion.Quantum
variable {d L m : ℕ} [NeZero d] {x y z : Hs d} {K : ℝ}


lemma Limited.dynamics (hx : Limited K x) (η : Bond d) (t : ℝ) : Limited K (η.U t x) := by
  refine Limited.extend (η.U t).continuous (fun a L X hX => ?_) hx
  let F : Factors d := ⟨a,L,X,X⟩
  apply Limited.tendsto (η.tendsto_UΛ t F.left)
  filter_upwards [F.eventually_fixed] with n hn
  let W := Factors.window n F.left F.right
  have e : W.left = F.left := hn.1
  rw [←e,Factors.left]
  dsimp only [W,Factors.window]
  rw [←η.emb_evo]
  apply Limited.localMatrix
  rw [opnorm_evo (η.HZ_conjTranspose _ _)]
  exact hn.2.2.2.1.trans hX

theorem Regular.dynamics (η : Bond d) (t : ℝ) : Regular (η.U t) := by
  refine ⟨η.U_unitary t,fun _ hx => hx.dynamics η t,fun x hx => ?_⟩
  have e : star (η.U t) x = η.U (-t) x := by
    calc star (η.U t) x = star (η.U t) (η.U t (η.U (-t) x)) := by
            rw [←η.U_add,add_neg_cancel,η.U_zero]
         _ = _ := DFunLike.congr_fun (η.U_unitary t).1 _
  rw [e]
  exact hx.dynamics η (-t)

theorem Regular.dynamics_multiplicative (η : Bond d) (t : ℝ) :
    (Regular.dynamics η t).Multiplicative := by
  apply Regular.of_local
  intro a r X Y
  let F : Factors d := ⟨a,r,X,Y⟩
  refine tendsto_nhds_unique (((observe d).continuous.tendsto _).comp
    (η.tendsto_UΛ t F.product)) ?_
  refine (pair_tendsto (η.tendsto_UΛ t F.left) (η.tendsto_UΛ t F.right)).congr' ?_
  filter_upwards [F.eventually_fixed] with n hn
  let W := Factors.window n F.left F.right
  have e : W.left = F.left := hn.1
  have e' : W.right = F.right := hn.2.1
  have e'' : W.product = F.product := hn.2.2.1
  rw [Function.comp_apply,←e'',←e,←e',Factors.left,Factors.right,Factors.product]
  dsimp only [W,Factors.window]
  rw [←η.emb_evo,←η.emb_evo,←η.emb_evo,pair_emb]
  exact congrArg (fun A => observe d (emb W.start W.size A))
    (Kpz.Singlet.evo_mul (η.HZ W.start W.size) t W.X W.Y).symm

end Kpz.ModeExclusion.Quantum
