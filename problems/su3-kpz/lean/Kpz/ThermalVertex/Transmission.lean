import Kpz.ThermalVertex.Defect
import Kpz.ThermalVertex.SpinSymmetry

/-!
# Transmission of a spin through one vertex

The normalized trace over the register gives a covariant operator
on the site. When the adjoint occurs once, the loss of a site spin
determines how much of the register spin is transferred to that site.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {R : Gate α d}


omit [DecidableEq α] in
theorem trace_left (M : PairM α (Fin d)) : ntr (trL M) = ntr M := by
  simp only [ntr,trace,diag_apply,trL_apply,Fintype.card_prod,Nat.cast_mul,
    Fintype.sum_prod_type,← Finset.mul_sum,mul_inv,← mul_assoc]
  rw [Finset.sum_comm,mul_comm ((Fintype.card (Fin d):ℂ)⁻¹)]

def siteChannel (R : Gate α d) : Module.End ℂ (One d) where
  toFun Y := trL (R.Rᴴ * siteHom α _ Y * R.R)
  map_add' Y Z := by rw [map_add,Matrix.mul_add,Matrix.add_mul,trL_add]
  map_smul' c Y := by
    rw [map_smul,Matrix.mul_smul,Matrix.smul_mul,trL_smul,RingHom.id_apply]

theorem site_covariant_of_comm {t : Fin N → Mat α}
    (h : ∀ a, Commute R.R (auxHom α _ (t a) + siteHom α _ (V.T a))) : ThermalCurrent.Covariant V (siteChannel R) := by
  intro a
  refine LinearMap.ext fun Y => ?_
  let T := auxHom α _ (t a) + siteHom α (Fin d) (V.T a)
  have e : adM T (siteHom α _ Y) = siteHom α _ (adM (V.T a) Y) := by
    rw [ad_apply,ad_apply,map_sub,map_mul,map_mul]
    unfold T
    rw [Matrix.add_mul,Matrix.mul_add,aux_site_comm,add_sub_add_left_eq_sub]
  have t (Z : PairM α (Fin d)) : trL (adM T Z) = adM (V.T a) (trL Z) := by
    unfold T
    rw [ad_apply,ad_apply,Matrix.add_mul,Matrix.mul_add,trL_sub,trL_add,trL_add,
      siteHom_apply,auxHom_apply,trL_kron_one_comm,trL_one_kron_mul,trL_mul_one_kron,
      add_sub_add_left_eq_sub]
  change trL (R.Rᴴ * siteHom α _ (adM (V.T a) Y) * R.R) =
    adM (V.T a) (trL (R.Rᴴ * siteHom α _ Y * R.R))
  have hr : Commute R.R T := h a
  have hs := comm_conjTranspose_of_unitary (mul_eq_one_comm.mp R.unit_left) hr
  rw [← t,ad_mul,ad_mul,ad_eq_zero hr.symm.eq,ad_eq_zero hs.symm.eq,
    Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,e]

theorem site_covariant (h : Rotates R A V) : ThermalCurrent.Covariant V (siteChannel R) :=
  site_covariant_of_comm (t := A.T) h

/-- The coefficient a is the fraction lost by a physical spin. -/
def Mode (V : Rep G (Fin d)) (R : Gate α d) (a : ℝ) :=
  ∀ b, trL (R.Rᴴ * siteR V b * R.R) = ((1-a:ℝ):ℂ) • V.T b

omit [Fintype α] [DecidableEq α] in
theorem spin_real {X : Mat α} (hx : Xᴴ = X) (hn : X ≠ 0) {z : ℂ}
    (hz : (z • X)ᴴ = z • X) : (z.re : ℂ) = z := by
  rw [conjTranspose_smul,hx] at hz
  have he : star z = z := smul_left_injective ℂ hn hz
  apply Complex.ext (by simp)
  have hj := congrArg Complex.im he
  rw [Complex.star_def,Complex.conj_im] at hj
  rw [Complex.ofReal_im]
  linarith

theorem exists_mode_of_comm {t : Fin N → Mat α}
    (h : ∀ a, Commute R.R (auxHom α _ (t a) + siteHom α _ (V.T a))) (hV : SingleSpin V)
    (hv : 0 < V.cT) (b : Fin N) : ∃ a : ℝ, Mode V R a := by
  obtain ⟨z,he⟩ := hV _ (site_covariant_of_comm h)
  have ht (a : Fin N) : trL (R.Rᴴ * siteR V a * R.R) = z • V.T a := by
    have hh := he (Pi.single a 1)
    rw [Rep.act_single] at hh
    exact hh
  have hn : V.T b ≠ 0 := by
    intro e
    have h := V.trace_orth b b
    rw [e,Matrix.mul_zero,ntr_zero,ite_eq_left rfl] at h
    exact Complex.ofReal_ne_zero.mpr hv.ne' h.symm
  have hr : (z.re:ℂ) = z := by
    apply spin_real (V.herm b) hn
    rw [← ht,← trL_conjTranspose,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,siteR,conjTranspose_kronecker,
      conjTranspose_one,V.herm,Matrix.mul_assoc]
  refine ⟨1-z.re,fun i => ?_⟩
  rw [sub_sub_cancel,hr,ht]

theorem exists_mode (h : Rotates R A V) (hV : SingleSpin V)
    (hv : 0 < V.cT) (b : Fin N) : ∃ a : ℝ, Mode V R a :=
  exists_mode_of_comm (t := A.T) h hV hv b

variable {a : ℝ}

theorem Mode.site (h : Mode V R a) (v : Fin N → ℝ) :
    ptrA (R.Rᴴ * siteHom α _ (V.act v) * R.R) = ((1-a:ℝ):ℂ) • V.act v := by
  have hb (b) : siteChannel R (V.T b) = ((1-a:ℝ):ℂ) • V.T b := h b
  change siteChannel R (V.act v) = _
  simp only [Rep.act,map_sum,map_smul,hb,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem Mode.from_aux [Nonempty α] (h : Mode V R a) (hr : Rotates R A V) (b : Fin N) :
    trL (R.Rᴴ * siteL A b * R.R - siteL A b) = (a:ℂ) • V.T b := by
  have hc : R.Rᴴ * (siteL A b + siteR V b) * R.R = siteL A b + siteR V b := by
    rw [Matrix.mul_assoc,← (show Commute R.R (siteL A b + siteR V b) from hr b).eq,
      ← Matrix.mul_assoc,R.unit_left,Matrix.one_mul]
  rw [Matrix.mul_add,Matrix.add_mul] at hc
  rw [eq_sub_of_add_eq hc,sub_right_comm,add_sub_cancel_left,trL_sub,h,
    siteR,trL_kron,ntr_one,one_smul,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,
    one_smul,sub_sub_cancel]

end Kpz.ThermalVertex
