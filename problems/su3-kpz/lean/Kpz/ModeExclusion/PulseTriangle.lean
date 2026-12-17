import Kpz.ModeExclusion.PulseLagged

/-!
# A triangular average of spin intervals

At each site we average a cut over the preceding k sites and the spin
over a triangular window of 2k−1 following sites. Every choice of offsets
preserves the time order needed for the scalar martingale estimate.
-/
noncomputable section

open Matrix Finset Filter Topology Kpz.Rows Kpz.Setting Kpz.Lax Kpz.ThermalState
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Cut
open scoped Matrix.Norms.L2Operator InnerProductSpace
namespace Kpz.ModeExclusion.Quantum
variable {d L m : ℕ} [NeZero d] {x y z : Hs d} {K : ℝ}

open Kpz.CurrentBound Microscopic Kpz.Fibre Kpz.LaxFamily Real
variable {n a s : ℕ} {S : Kpz.LaxFamily.Setting n d}
  {T : Hs d →L[ℂ] Hs d} {A : Fin n → Hs d}
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (hS : IsDefiningSU S) (R : RectangleModule ι d a s)
  (ha : a < d) (ha₁ : 1 ≤ a) (hs : 1 ≤ s)


open Kpz.Profile.Optical

def triangleAt (x k : ℕ) (X Y : Hs d) :=
  pair d (Sh ((x:ℤ)-k) (spread k X)) (Sh ((x:ℤ)+k) ((k:ℂ)⁻¹ • spread k Y))

def triangle (L k : ℕ) :=
  ((rowDenom a s 0:ℂ)⁻¹) • ∑ i, ∑ x ∈ range L, triangleAt x k
    (spinCut hS R ha.le ha₁ 0 i) (sitePulse (S.V.T i) k)

lemma triangle_shift (q : Matrix (Fin d) (Fin d) ℂ) (x k : ℕ) :
    Sh ((x:ℤ)+k) ((k:ℂ)⁻¹ • spread k (sitePulse q k)) =
      cutMean k (fun c => cutMean k (fun b => qv q (x+((k+b-c:ℕ):ℤ)))) := by
  rw [spread,←cutMean_smul,map_cutMean]
  rw [cutMean_comm]
  refine cutMean_congr fun b hb => ?_
  rw [sitePulse,map_sum,←show cutMean k (fun c => Sh b (qv q (-(c:ℤ)))) =
    (k:ℂ)⁻¹ • ∑ c ∈ range k, Sh b (qv q (-(c:ℤ))) from rfl,map_cutMean]
  refine cutMean_congr fun c hc => ?_
  rw [Sh_qv,Sh_qv]
  congr 1
  omega

lemma triangle_one (i : Fin n) (x k : ℕ) :
    triangleAt x k (spinCut hS R ha.le ha₁ 0 i) (sitePulse (S.V.T i) k) =
      cutMean k (fun c => cutMean k (fun b => cutMean k (fun l =>
        let z := k+b-c
        pair d (past hS R ha₁ ha (S.V.T i) 0 (x+(z:ℤ)-((k+z-l-1:ℕ):ℤ)))
          (qv (S.V.T i) (x+(z:ℤ)))))) := by
  rw [triangleAt,triangle_shift,spread,map_cutMean,map_cutMean]
  refine cutMean_congr fun c hc => ?_
  rw [map_cutMean]
  refine cutMean_congr fun b hb => ?_
  rw [←ContinuousLinearMap.flip_apply,map_cutMean]
  refine cutMean_congr fun l hl => ?_
  simp only [ContinuousLinearMap.flip_apply,past,spinCut,Sh_add]
  rw [bn_translate _ _ (_ - 1)]
  rw [show (x:ℤ)+((k+b-c:ℕ):ℤ)-((k+(k+b-c)-l-1:ℕ):ℤ)-1 = x-(k:ℤ)+l by omega]

lemma triangle_eq (L k : ℕ) :
    triangle hS R ha ha₁ L k =
      cutMean k (fun c => cutMean k (fun b => cutMean k (fun l =>
        let z := k+b-c
        delayedMark hS R ha ha₁ L (k+z-l-1) z))) := by
  simp only [triangle,triangle_one hS R ha ha₁,delayedMark,cutMean_smul,cutMean_sum]

end Kpz.ModeExclusion.Quantum
