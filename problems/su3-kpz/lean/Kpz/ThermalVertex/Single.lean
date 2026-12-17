import Kpz.ThermalVertex.Transmission

/-!
# The same transfer coefficient in the two directions

Conservation identifies the squared errors in the two spin channels.
The coefficients differ only by the ratio of normalized spin variances.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {R : Gate α d}


variable {a u : ℝ}

omit [DecidableEq α] in
theorem ms_neg (X : Mat α) : ms (-X) = ms X := by
  simp [ms]

theorem ms_change {U : Mat α} (hu : Uᴴ * U = 1) (D : Mat α) :
    ms (adM D U) = 2 * (ms D - (ntr (Dᴴ * (Uᴴ * D * U))).re) := by
  have hs : Uᴴᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose,mul_eq_one_comm.mp hu]
  rw [← ms_left hs,ad_apply,Matrix.mul_sub,← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul,
    ← neg_sub,ms_neg,ms_sub,ms_left hs,ms_right hu,← Matrix.mul_assoc Uᴴ D]
  ring

theorem ms_return {U : Mat α} (hu : Uᴴ * U = 1) (D : Mat α) :
    ms (D + Uᴴ * D * U) = 4 * ms D - ms (adM D U) := by
  have hs : Uᴴᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose,mul_eq_one_comm.mp hu]
  rw [ms_add,ms_right hu,ms_left hs,ms_change hu]
  ring

theorem transferred (hr : Rotates R A V) (b : Fin N) :
    ms (adM (siteL A b) R.R) = ms (adM (siteR V b) R.R) := by
  have he : adM R.R (siteL A b + siteR V b) = 0 := ad_eq_zero (hr b).eq
  rw [map_add,ad_skew,ad_skew R.R,← neg_add,neg_eq_zero,← eq_neg_iff_add_eq_zero] at he
  rw [he,ms_neg]

variable [Nonempty α] [NeZero d]

omit [NeZero d] in
theorem site_ms (α : Type) [Fintype α] [DecidableEq α] [Nonempty α]
    (V : Rep G (Fin d)) (b : Fin N) :
    ms (siteR V b : PairM α (Fin d)) = V.cT := by
  rw [ms,siteR,conjTranspose_kronecker,conjTranspose_one,V.herm,
    ← mul_kronecker_mul,Matrix.one_mul,ntr_kronecker,ntr_one,one_mul,
    V.trace_orth,ite_eq_left rfl,Complex.ofReal_re]

omit [NeZero d] in
theorem Mode.change (h : Mode V R a) (b : Fin N) :
    ms (adM (siteR V b) R.R) = 2 * V.cT * a := by
  have hh : (siteR V b : PairM α (Fin d))ᴴ = siteR V b := by
    rw [siteR,conjTranspose_kronecker,conjTranspose_one,V.herm]
  rw [ms_change R.unit_left,site_ms,hh,← trace_left]
  have he (X : PairM α (Fin d)) : trL (siteR V b * X) = V.T b * trL X :=
    trL_one_kron_mul _ _
  rw [he,h,mul_smul_comm,ntr_smul,V.trace_orth,ite_eq_left rfl,
    ← Complex.ofReal_mul,Complex.ofReal_re]
  ring

theorem Mode.bounds (h : Mode V R a) (hv : 0 < V.cT) (he : GateAt A V u R.R)
    (b : Fin N) {M : ℝ} (hm : ‖pairX A V‖ ≤ M) :
    2 * u^2 * a ≤ G.Cadj * A.cT ∧ G.Cadj * A.cT ≤ 2 * (u^2 + M^2) * a := by
  obtain ⟨h₁,h₂⟩ := defect_bounds he b hm
  rw [h.change] at h₁ h₂
  constructor <;> apply le_of_mul_le_mul_right _ hv
  · linarith only [h₁]
  · linarith only [h₂]

omit [Nonempty α] in
theorem aux_change {z : ℝ} (b : Fin N)
    (he : trR (R.Rᴴ * siteL A b * R.R) = (z:ℂ) • A.T b) :
    ms (adM (siteL A b) R.R) = 2 * A.cT * (1-z) := by
  have hh : (siteL A b : PairM α (Fin d))ᴴ = siteL A b := by
    rw [siteL,conjTranspose_kronecker,conjTranspose_one,A.herm]
  have hp : ms (siteL A b : PairM α (Fin d)) = A.cT := by
    rw [ms,hh,siteL,← mul_kronecker_mul,Matrix.one_mul,ntr_kronecker,
      ntr_one,mul_one,A.trace_orth,ite_eq_left rfl,Complex.ofReal_re]
  rw [ms_change R.unit_left,hp,hh,← trace_right]
  have hg (X : PairM α (Fin d)) : trR (siteL A b * X) = A.T b * trR X :=
    trR_kron_mul _ _
  rw [hg,he,mul_smul_comm,ntr_smul,A.trace_orth,ite_eq_left rfl,
    ← Complex.ofReal_mul,Complex.ofReal_re]
  ring

theorem Mode.aux (h : Mode V R a) (hr : Rotates R A V) (hA : SingleSpin A)
    (ha : 0 < A.cT) (b : Fin N) (v : Fin N → ℝ) :
    trR (R.Rᴴ * auxHom α (Fin d) (A.act v) * R.R) =
      ((1-a*V.cT/A.cT:ℝ):ℂ) • A.act v := by
  obtain ⟨z,he⟩ := hA _ (channel_covariant (A:=A) (D:=V.T) (1 : One d) R.unit_left hr (fun _ => Commute.one_left _))
  have ht (v : Fin N → ℝ) : trR (R.Rᴴ * auxHom α (Fin d) (A.act v) * R.R) =
      z • A.act v := by
    have hh := he v
    rw [channel,LinearMap.comp_apply,contract_eq,map_one,Matrix.one_mul,vcj_apply] at hh
    exact hh
  have hb := ht (Pi.single b 1)
  rw [Rep.act_single,auxHom_apply] at hb
  have hn : A.T b ≠ 0 := by
    intro e
    have h := A.trace_orth b b
    rw [e,Matrix.mul_zero,ntr_zero,ite_eq_left rfl] at h
    exact Complex.ofReal_ne_zero.mpr ha.ne' h.symm
  have hr' : (z.re:ℂ) = z := by
    apply spin_real (A.herm b) hn
    rw [← hb,← trR_conjTranspose,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,conjTranspose_kronecker,
      conjTranspose_one,A.herm,Matrix.mul_assoc]
  rw [← hr'] at hb
  have hq := aux_change (A := A) (R := R) (z := z.re) b hb
  rw [transferred hr,h.change] at hq
  have hz : 1-a*V.cT/A.cT = z.re := by
    rw [sub_eq_iff_eq_add',← sub_eq_iff_eq_add,eq_div_iff ha.ne']
    linarith
  rw [ht,hz,hr']

end Kpz.ThermalVertex
