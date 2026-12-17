import Kpz.ThermalCurrent.VertexPartial
import Kpz.Yangian.RootIdentity
import Kpz.LaxFamily.Fresh

/-!
# Reduction of the double commutator to the adjoint Casimir

Only one identity for the physical generators is required.
Consequently the same computation works directly on an isolated
site and on a site embedded in a longer interval.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.Rows.Finite

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Matrix (α × ι) (α × ι) ℂ} {U Y : Matrix ι ι ℂ}

/-- The physical generators can act on one site of a larger space. -/
def VertexSpin (G : LieAlg N) (W : Fin N → Matrix ι ι ℂ) :=
  ∀ a, ∑ b, ∑ c, (G.f b c a:ℂ) • adM (W b) (W c) =
    (Complex.I * G.Cadj:ℂ) • W a

omit [Fintype α] [DecidableEq α] in
theorem vertexSpin_rep (V : Rep G ι) : VertexSpin G V.T := V.sum_f_comm

theorem vertexSpin_loc (V : Rep G (Fin d)) (i : Fin n) :
    VertexSpin G (fun a => loc i (V.T a)) := by
  intro a
  have h := congrArg (locL i) (vertexSpin_rep V a)
  simp only [map_sum,map_smul] at h
  simp_rw [ad_loc]
  exact h

variable (A : Rep G α) (W : Fin N → Matrix ι ι ℂ)

/-- Pair the auxiliary and physical generators. -/
def vertexCoupling := ∑ b, auxHom α ι (A.T b) * siteHom α ι (W b)

theorem vertex_first (hm : ∀ b, Commute M (siteHom α ι (W b))) :
    ptrA (adM (vertexCoupling A W) M) = 0 := by
  rw [vertexCoupling,ad_sum_left,← ptrAL_apply,map_sum]
  exact sum_eq_zero fun b _ => vertexMoment_ad_zero (hm b) _

theorem vertex_casimir (hw : VertexSpin G W) :
    ∑ b, ∑ c, adM (W b) (W c) * vertexMoment M (adM (A.T b) (A.T c)) =
      -((G.Cadj:ℂ) • ∑ a, W a * vertexMoment M (A.T a)) := by
  have he (b c : Fin N) : adM (A.T b) (A.T c) =
      Complex.I • ∑ a, (G.f b c a:ℂ) • A.T a := A.comm b c
  have hf (b c a : Fin N) :
      adM (W b) (W c) * (Complex.I • ((G.f b c a:ℂ) • vertexMoment M (A.T a))) =
        Complex.I • (((G.f b c a:ℂ) • adM (W b) (W c)) * vertexMoment M (A.T a)) := by
    rw [mul_smul_comm,mul_smul_comm,smul_mul_assoc]
  have hg (b c : Fin N) :
      adM (W b) (W c) * vertexMoment M (adM (A.T b) (A.T c)) =
        ∑ a, Complex.I • (((G.f b c a:ℂ) • adM (W b) (W c)) * vertexMoment M (A.T a)) := by
    rw [he, map_smul, map_sum, Finset.smul_sum, Finset.mul_sum]
    exact sum_congr rfl fun a _ => by rw [map_smul,hf]
  simp_rw [hg]
  have hex (F : Fin N → Fin N → Fin N → Matrix ι ι ℂ) :
      ∑ b, ∑ c, ∑ a, F b c a = ∑ a, ∑ b, ∑ c, F b c a := by
    calc
      _ = ∑ b, ∑ a, ∑ c, F b c a := sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  rw [hex,Finset.smul_sum,← Finset.sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [← Finset.smul_sum,← Finset.sum_mul,hw a,smul_mul_assoc,smul_smul,
    ← mul_assoc,Complex.I_mul_I,neg_one_mul,neg_smul]

theorem vertex_second (hw : VertexSpin G W) (hm : ∀ b, Commute M (siteHom α ι (W b))) :
    ptrA (adM (vertexCoupling A W) (adM (vertexCoupling A W) M)) =
      -((G.Cadj:ℂ) • ∑ a, W a * vertexMoment M (A.T a)) := by
  rw [← vertex_casimir A W hw,vertexCoupling,ad_sum_left,ad_sum_left,
    ← ptrAL_apply,map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [map_sum,map_sum]
  exact sum_congr rfl fun c _ => vertexMoment_double (hm b) (hm c) _ _

end Kpz.ThermalCurrent
