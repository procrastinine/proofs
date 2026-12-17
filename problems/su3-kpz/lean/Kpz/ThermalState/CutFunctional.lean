import Kpz.ThermalState.Invariance

/-!
# The crossing identity for an invariant functional

A common infinitesimal rotation can be moved from one partial spin
to the other. This calculation applies to any invariant functional,
so a thermal mean can include an invariant observable on either
side of the cut.
-/

noncomputable section
open Matrix Finset
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    (f : Matrix (Cfg d n) (Cfg d n) ℂ →ₗ[ℂ] ℂ) (k : Fin n) (p q r : One d)

def rotationZero : Prop := ∀ A, f (adM (∑ i : Fin n, loc i p) A) = 0

theorem rotationZero.cross (hp : rotationZero f p) :
    f (left k (adM p q) * right k r) = -f (left k q * right k (adM p r)) := by
  have h := hp (left k q * right k r)
  rw [ad_mul, map_add] at h
  simp only [left, right, map_sum, total_ad] at h
  exact eq_neg_of_add_eq_zero_left h

theorem rotationZero.twice (hp : rotationZero f p) (hq : rotationZero f q) :
    f (left k (adM q (adM p q)) * right k p) =
      -f (left k q * right k (adM p (adM p q))) := by
  have hn (x : One d) : right k (-x) = -right k x := by
    unfold right
    exact (show ∑ i ∈ Ici k, locL i (-x) = -∑ i ∈ Ici k, locL i x by
      simp only [map_neg, Finset.sum_neg_distrib])
  rw [hq.cross f k q _ p,show adM q p = -adM p q by rw [ad_apply,ad_apply,neg_sub], hn, Matrix.mul_neg,map_neg, neg_neg,
    hp.cross f k p q _]

theorem crossing_functional [NeZero d] (v : Fin N → ℝ)
    (ha : ∀ a, rotationZero f (V.T a)) (hv : rotationZero f (V.act v)) :
    f (spinDeriv (left k (V.act v)) (ordered V (V.act v) n)) =
      -(G.Cadj:ℂ) * f (left k (V.act v) * right k (V.act v)) := by
  rw [spinDeriv,cut_expand,map_sum]
  have hc (a : Fin N) := rotationZero.twice f k (V.T a) (V.act v) (ha a) hv
  simp_rw [hc]
  rw [Finset.sum_neg_distrib, ← map_sum, ← Finset.mul_sum, neg_mul, ← smul_eq_mul (G.Cadj:ℂ),
    ← map_smul, ← Matrix.mul_smul]
  congr 3
  unfold right
  rw [Finset.sum_comm]
  have hcas : ∑ a, adM (V.T a) (adM (V.T a) (V.act v)) = (G.Cadj:ℂ) • V.act v :=
    V.cas_act v
  simp only [← loc_sum, hcas, loc_smul, Finset.smul_sum]

variable (H W : Matrix (Cfg d n) (Cfg d n) ℂ) (β : ℝ)

def insertedMean : Matrix (Cfg d n) (Cfg d n) ℂ →ₗ[ℂ] ℂ where
  toFun X := gibbs H β (W * X)
  map_add' X Y := by rw [Matrix.mul_add,gibbs_add]
  map_smul' c X := by rw [Matrix.mul_smul,gibbs_smul]; rfl

theorem insertedMean_rotation (hh : Commute H (∑ i : Fin n, loc i p))
    (hw : Commute W (∑ i : Fin n, loc i p)) : rotationZero (insertedMean H W β) p := by
  intro A
  change gibbs H β (W * _) = _
  rw [ad_apply,Matrix.mul_sub,gibbs_sub,← mul_assoc,hw.eq,mul_assoc,← mul_assoc W,
    gibbs_cycle _ _ _ _ hh,sub_self]

end Kpz.ThermalState
