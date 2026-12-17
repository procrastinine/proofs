import Kpz.ModeExclusion.PulseFix

/-!
# Product estimates for the triangular average under two evolutions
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
variable {M N k : ℕ} {r : ℝ}


variable {T' : Hs d →L[ℂ] Hs d} {h : Regular T} {h' : Regular T'}
  {W : ℝ}

lemma move_pair (hx : h.Multiplicative) (hx' : h'.Multiplicative) (x y : Hs d) :
    ‖h.act (pair d x y) - h'.act (pair d x y)‖ ≤
      ‖T x - T' x‖*‖y‖ + ‖x‖*‖T y - T' y‖ := by
  have e : pair d (T x) (T y) - pair d (T' x) (T' y) =
      pair d (T x - T' x) (T y) + pair d (T' x) (T y - T' y) := by
    simp only [map_sub,sub_apply]
    abel
  rw [hx,hx',e]
  refine (norm_add_le _ _).trans ((add_le_add (pair_norm _ _) (pair_norm _ _)).trans_eq ?_)
  rw [h.norm_eq,h'.norm_eq]

lemma move_triangleAt (hm : h.Multiplicative) (hm' : h'.Multiplicative)
    (ht : ShComm T) (ht' : ShComm T') (x k : ℕ) (X Y : Hs d) :
    ‖h.act (triangleAt x k X Y) - h'.act (triangleAt x k X Y)‖ ≤
      (k:ℝ)⁻¹ * (‖T (spread k X)-T' (spread k X)‖*‖Y‖ +
        ‖X‖*‖T (spread k Y)-T' (spread k Y)‖) := by
  unfold triangleAt
  refine (move_pair hm hm' _ _).trans ?_
  rw [ht,ht',←map_sub,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,
    norm_smul,LinearIsometryEquiv.norm_map,ht,ht',←map_sub,LinearIsometryEquiv.norm_map,
    map_smul,map_smul,←smul_sub,norm_smul,norm_inv,Complex.norm_natCast]
  rw [mul_add]
  refine add_le_add (le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (spread_norm k Y) (by positivity)) (norm_nonneg _)) (le_of_eq (by ring)))
    (le_trans (mul_le_mul_of_nonneg_right (spread_norm k X) (by positivity)) (le_of_eq (by ring)))

def triangleFactor (S : Kpz.LaxFamily.Setting n d) := (n:ℝ)*(√S.V.cT+spinFactor S)

omit [NeZero d] in
lemma triangle_nonneg (S : Kpz.LaxFamily.Setting n d) : 0 ≤ triangleFactor S := by
  unfold triangleFactor spinFactor
  positivity

lemma move_triangle (hm : h.Multiplicative) (hm' : h'.Multiplicative)
    (ht : ShComm T) (ht' : ShComm T') (hk : √k ≤ RectangleModule.halfWidth a s)
    (hW : 0 ≤ W)
    (hx : ∀ i, let z := spread k (spinCut hS R ha.le ha₁ 0 i)
      ‖T z - T' z‖ ≤ W)
    (hy : ∀ i, let z := spread k (sitePulse (S.V.T i) k)
      ‖T z - T' z‖ ≤ W)
    (L : ℕ) :
    ‖h.act (triangle hS R ha ha₁ L k) - h'.act (triangle hS R ha ha₁ L k)‖ ≤
      ‖((Optical.rowDenom a s 0:ℂ)⁻¹)‖ *
        (L * (k:ℝ)⁻¹ * triangleFactor S * W * RectangleModule.halfWidth a s) := by
  have hw := spinCut_norm hS R ha ha₁ 0
  let N := RectangleModule.halfWidth a s
  let P := (k:ℝ)⁻¹ * (W * (N*√S.V.cT) + (spinFactor S * N)*W)
  let atSite (i : Fin n) (x : ℕ) := triangleAt x k (spinCut hS R ha.le ha₁ 0 i) (sitePulse (S.V.T i) k)
  have hp (i : Fin n) (x : ℕ) : ‖h.act (atSite i x) - h'.act (atSite i x)‖ ≤ P := by
    refine (move_triangleAt hm hm' ht ht' _ _ _ _).trans ?_
    rw [spin_interval_norm]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul (hx i) (mul_le_mul_of_nonneg_right hk (sqrt_nonneg _)) (by positivity) hW)
      (mul_le_mul (hw i) (hy i) (norm_nonneg _) ((norm_nonneg _).trans (hw i)))) (by positivity)
  simp only [triangle,map_smul,map_sum,←smul_sub,norm_smul,←Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  refine (sum_le_sum fun i (_ : i ∈ univ) => (norm_sum_le _ _).trans
    (sum_le_sum fun x (_ : x ∈ range L) => hp i x)).trans_eq ?_
  simp only [sum_const,card_range,card_univ,Fintype.card_fin,nsmul_eq_mul,P,N,triangleFactor]
  ring

lemma move_smooth (hm : h.Multiplicative) (hm' : h'.Multiplicative)
    (ht : ShComm T) (ht' : ShComm T') {s u : ℝ} (hs : 4 < s)
    (hN : a < 2*N) (hM : 1 ≤ M)
    (hm₁ : √M ≤ 2^32*s^32) (hk : k ≤ (N:ℝ)^2)
    (hk' : (N:ℝ)^2/k ≤ 4*u)
    (hx : ∀ i, let z := spread k (spinCut hS (exteriorRectangle ha.le (2*N-a)) ha.le ha₁ 0 i)
      ‖T z - T' z‖ ≤ √W*N/s^33)
    (hy : ∀ i, let z := spread k (sitePulse (S.V.T i) k)
      ‖T z - T' z‖ ≤ √W*N/s^33) :
    ‖h.act (smoothWitness hS ha ha₁ N M k) - h'.act (smoothWitness hS ha ha₁ N M k)‖ ≤
      2^32 * (4*u) * triangleFactor S * √W/s := by
  have hh : RectangleModule.halfWidth a (2*N-a) = N := by
    unfold RectangleModule.halfWidth
    rw [Nat.cast_sub hN.le]
    push_cast
    ring
  have hc := triangle_nonneg S
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm₀ : 0 < (M:ℝ) := Nat.cast_pos.mpr (by omega)
  have h₁ : √k ≤ RectangleModule.halfWidth a (2*N-a) := by
    rw [hh,Real.sqrt_le_iff]
    exact ⟨by positivity,hk⟩
  have h₂ := move_triangle hS (exteriorRectangle ha.le (2*N-a)) ha ha₁ hm hm' ht ht'
    h₁ (W:=√W*N/s^33) (by positivity) hx hy (M*N^2)
  rw [hh,norm_inv,Complex.norm_real,Real.norm_eq_abs,width_exact hN.le,
    abs_of_nonneg (sq_nonneg _),Nat.cast_mul,Nat.cast_pow] at h₂
  rw [smoothWitness,map_smul,map_smul,←smul_sub,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_
  calc
    _ = √M*((N:ℝ)^2/k)*triangleFactor S*√W/s^33 := by
      field_simp
      rw [Real.sq_sqrt hm₀.le]
    _ ≤ (2^32*s^32)*(4*u)*triangleFactor S*√W/s^33 := by gcongr
    _ = _ := by field_simp

lemma displacement_compare (h : Regular T) (h' : Regular T')
    (F : TraceSpace d) (Y : Hs d) :
    ‖observe d (T Y - Y)‖ ≤
      2*‖F-observe d Y‖ + ‖h.act F - h'.act F‖ + ‖observe d (T' Y - Y)‖ := by
  rw [map_sub,map_sub,←h.act_observe,←h'.act_observe]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (h'.act (observe d Y)) _).trans
    (add_le_add_left ?_ _)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (h.act F) _).trans ?_
  rw [←map_sub,LinearIsometry.norm_map,norm_sub_rev (observe d Y) F]
  refine (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ (h'.act F) _) _).trans_eq ?_
  rw [←map_sub,LinearIsometry.norm_map]
  ring

end Kpz.ModeExclusion.Quantum
