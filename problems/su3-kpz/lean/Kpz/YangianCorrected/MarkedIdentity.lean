import Kpz.YangianCorrected.MarkedSlope
import Kpz.YangianCorrected.PhysicalSymbol

/-!
# The finite train identity before compression to unitaries

At the two ends an auxiliary correction is a multiple of the local
spin. The physical commutator condition identifies their two shifts
with the infinitesimal time evolution of the entire row.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected
open Axis

namespace Cartesian.Family

variable {ι α : Type} [Fintype α] [DecidableEq α]
variable {F : Family ι (Mat α)} {t : Finset ι} {m l k n L r p s : ℕ} {K : ℝ}

open Kpz.Yangian.Corrected.Symmetric Fundamental
variable [DecidableEq ι] {i : ι} {c : ℂ} {j : ℕ}


open Complex
variable {H : Mat α} {o : ι}

lemma parameter_insert (hi : i ∈ F.active t m n) (z c : ℂ) :
    F.encoded.parameter m n (F.active t m n) (insert i c (fun _ => 1) z) =
      F.encoded.parameter m n (F.active t m n) (fun _ => 1) -
        (c*z) • F.encoded.term i := by
  have he (k : ι) : insert i c (fun _ => 1) z k • F.encoded.term k =
      (1:ℂ) • F.encoded.term k + if i = k then (c*z) • F.encoded.term i else 0 := by
    by_cases hk : k = i
    · simp [insert,hk,add_smul]
    · simp [insert,Function.update_of_ne hk,Ne.symm hk]
  simp only [Chain.parameter,he,sum_add_distrib,sum_ite_eq,ite_eq_left hi]
  abel

lemma parameter_derivative (hi : i ∈ F.active t m n) (c : ℂ) (a : Axis) :
    HasDerivAt (fun z => F.encoded.parameter m n (F.active t m n)
      (insert i c (fun _ => 1) z) a) (-(c • F.encoded.term i a)) 0 := by
  simp only [parameter_insert hi,Pi.sub_apply,Pi.smul_apply]
  have hd := (hasDerivAt_id' (0:ℂ)).const_mul c
  rw [mul_one] at hd
  exact (hd.smul_const _).const_sub _

private lemma derivative_linear {B : Type*} [Ring B] [Algebra ℂ B] (D : B →ₗ[ℂ] B)
    (X : Cartesian B) (a : Axis) :
    D (double X a) = double (fun j => D (X j)) a := by
  cases a <;> simp only [double,level,basis,Pi.add_apply,Pi.smul_apply,map_smul,map_add,map_sub]

structure EndEquation (F : Family ι (Mat α)) (t : Finset ι) (m n : ℕ)
    (H : Mat α) (i o : ι) : Prop where
  enter : i ∈ F.active t m n
  leave : o ∈ F.active t m n
  total : ∀ a, Commute H (Q F.S m n a)
  boundary : ∀ a, I • (H * F.corrected t m n a - F.corrected t m n a * H) =
    F.z i a - F.z o a

lemma EndEquation.parameter (h : F.EndEquation t m n H i o) (a : Axis) :
    TwoEnds H
      (fun z => F.encoded.parameter m n (F.active t m n) (insert i (-I) (fun _ => 1) z) a)
      (fun z => F.encoded.parameter m n (F.active t m n) (insert o I (fun _ => 1) z) a) := by
  let D : Mat α →ₗ[ℂ] Mat α := {
    toFun X := I • (H * X - X * H)
    map_add' X Y := by rw [mul_add,add_mul,add_sub_add_comm,smul_add]
    map_smul' c X := by rw [mul_smul_comm,smul_mul_assoc,← smul_sub,smul_comm];rfl }
  have he : (fun j => D (F.corrected t m n j)) = F.z i - F.z o := funext h.boundary
  have hh := derivative_linear D (F.corrected t m n) a
  rw [he,show double (F.z i - F.z o) = double (F.z i) - double (F.z o)
    from (doubleHom (A:=Mat α)).map_sub (F.z i) (F.z o), Pi.sub_apply] at hh
  refine TwoEnds.intro (by rw [insert_initial,insert_initial])
    (parameter_derivative h.enter _ _) (parameter_derivative h.leave _ _) ?_
  rw [insert_initial,parameter_eq,Pi.neg_apply,mul_neg,neg_mul]
  change -(-I • double (F.z i) a) + -(I • double (F.z o) a) = _
  simp only [neg_smul,neg_neg,← sub_eq_add_neg,← smul_sub,← hh]
  change I • I • (_ : Mat α) = _
  rw [smul_smul,I_mul_I,neg_one_smul]
  abel

lemma EndEquation.identity (h : F.EndEquation t m n H i o) (x : ℂ) (p s : ℕ) :
    TwoEnds (siteHom (SymIdx 2 s) α H)
      (F.moved t p s m n x i (-I)) (F.moved t p s m n x o I) := by
  refine ends_series (q:=Corrected.total F.encoded.site m n) ?_ h.parameter p s x
  intro a
  rw [← F.basis_Q]
  cases a
  · exact (h.total 0).add_right ((h.total 1).smul_right I)
  · exact (h.total 0).sub_right ((h.total 1).smul_right I)
  · exact (h.total 2).add_right (h.total 2)

lemma EndEquation.train (h : F.EndEquation t m n H i o) {x : ℂ}
    (hu : IsUnit (F.model t p s m n x)) :
    let X := F.model t p s m n x
    let T := siteHom (SymIdx 2 s) α H
    X * (T + F.incoming t p s m n x i (-I)) =
      (T - F.outgoing t p s m n x o I) * X := by
  have hv := (h.identity x p s).law
  rw [moved_initial] at hv
  dsimp only [incoming,outgoing]
  rw [mul_add,sub_mul,← mul_assoc,Ring.mul_inverse_cancel _ hu,one_mul,
    mul_assoc _ (Ring.inverse _),Ring.inverse_mul_cancel _ hu,mul_one]
  linear_combination (norm := abel) hv

end Cartesian.Family
end Kpz.Yangian.Corrected

