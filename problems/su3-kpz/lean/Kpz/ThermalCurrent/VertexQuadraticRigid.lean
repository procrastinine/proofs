import Kpz.ThermalCurrent.VertexQuadraticEquilibrium

/-!
# Rigidity of a one-spin step

If scattering leaves no physical component, the projected change in
the register must vanish. Indeed the scalar imaginary part of the
physical trace forces an anticommutator equation for this change.
Its coefficient is close to the identity.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir

variable {M : Fin N → Mat α}

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable [NeZero d] {η : Bond d} {β u : ℝ}

open Kpz.Profile.Scatter.Gap

omit [NeZero d] in
lemma common_center (u : ℝ) (X : Mat α) :
    center (adM (P.gate u).R (auxHom α _ X)) =
      center (adM (P.gate u).Rᴴ (auxHom α _ X)) := by
  have he := P.L_difference u
  rw [P.normalized_L,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal] at he
  have ht : adM (P.L u - (P.L u)ᴴ) (auxHom α _ X) =
      adM (P.L u) (auxHom α _ X) - adM (P.L u)ᴴ (auxHom α _ X) := by
    rw [ad_apply,ad_apply,ad_apply,Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [P.normalized_L,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,he] at ht
  have hv := congrArg center ht
  rw [ad_smul_left,ad_smul_left,ad_smul_left,map_smul,P.center_skew,smul_zero,
    map_sub,map_smul,map_smul,← smul_sub] at hv
  exact sub_eq_zero.mp ((smul_eq_zero.mp hv.symm).resolve_left
    (Complex.ofReal_ne_zero.mpr (r_pos s P.pos u).ne'))

variable [Nonempty α]

private lemma center_kernel {R Z : PairM α (Fin d)} (hr : ‖R-1‖ ≤ 1/8)
    (hZ : center Z = Z) (h : center (R*Z) = center (-(Z*Rᴴ))) : Z = 0 := by
  have he : center ((R-1)*Z) + center (Z*(R-1)ᴴ) = (-2:ℂ) • Z := by
    rw [map_neg] at h
    rw [conjTranspose_sub,conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,
      one_mul,mul_one,map_sub,map_sub,hZ,h]
    module
  have h₁ := (center_norm _).trans (left_hn (R-1) Z)
  have h₂ := (center_norm _).trans (right_hn Z (R-1)ᴴ)
  rw [Matrix.l2_opNorm_conjTranspose] at h₂
  have hp := (hn_add_le _ _).trans (add_le_add h₁ h₂)
  rw [he,hn_smul,norm_neg,Complex.norm_ofNat] at hp
  exact hn_eq_zero (by nlinarith [hn_nonneg Z])

theorem remains (hu : 32*width s h ≤ u)
    (he : vcj (P.gate u).R X = auxHom α _ Y) : X = Y := by
  let R := (P.gate u).R
  let A := auxHom α (Fin d) X
  let B := auxHom α (Fin d) Y
  have hl : Rᴴ * R = 1 := (P.gate u).unit_left
  have hr : R * Rᴴ = 1 := (P.gate u).unit_right
  have hm : Rᴴ * A * R = B := he
  have hp : adM R A = R * (A-B) := by
    rw [ad_apply,Matrix.mul_sub,← hm,← Matrix.mul_assoc,← Matrix.mul_assoc,hr,one_mul]
  have hq : adM Rᴴ A = -((A-B)*Rᴴ) := by
    rw [ad_apply,Matrix.sub_mul,← hm,Matrix.mul_assoc _ R Rᴴ,hr,mul_one,neg_sub]
  have hc : center (adM R A) = center (adM Rᴴ A) := P.common_center _ _
  rw [hp,hq] at hc
  have hz : center (A-B) = A-B := by rw [map_sub,show center A = A from center_aux _,
    show center B = B from center_aux _]
  have hg := sub_eq_zero.mp (center_kernel (P.gate_near hu) hz hc)
  have ht := congrArg trR hg
  change trR (X ⊗ₖ (1:Mat (Fin d))) = trR (Y ⊗ₖ (1:Mat (Fin d))) at ht
  rwa [trR_kron_one,trR_kron_one] at ht

omit [Nonempty α] in
lemma trace_W_sq :
    trR (P.W^2) = (V.cT:ℂ) • P.K + ((h:ℂ)/2)^2 • 1 := by
  have h₁ : trR P.X = 0 := by simp [Quadratic.X,coupling,trR_sum,trR_kron,V.ntr_T]
  have h₂ : trR (P.X * P.X) = (V.cT:ℂ) • P.K := by
    unfold Quadratic.X coupling K cas
    rw [Finset.sum_mul,trR_sum]
    simp_rw [Finset.mul_sum,trR_sum,trR_kron_mul_kron,V.trace_orth,ite_smul,zero_smul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.smul_sum]
  change trR ((P.X + ((h:ℂ)/2) • 1)^2) = _
  rw [sq,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,one_mul,mul_one,one_mul,trR_add,trR_add,trR_add,h₂,
    trR_smul,trR_smul,trR_smul,h₁,smul_zero,zero_add,add_zero,trR_one,smul_smul,sq]

omit [Nonempty α] in
private lemma read_K (hv : 0 < V.cT)
    (he : Commute (auxHom α _ X) (P.W^2)) : Commute X P.K := by
  have ht := congrArg trR he.eq
  rw [auxHom_apply,trR_kron_mul,trR_mul_kron,P.trace_W_sq,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,one_mul,mul_one,
    add_left_inj] at ht
  exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hv.ne') ht

omit [Nonempty α] [NeZero d] in
private lemma preserved : Commute (P.K ⊗ₖ (1:Mat (Fin d))) P.W := by
  refine Commute.add_right ?_ ((Commute.one_right _).smul_right _)
  unfold coupling
  rw [commute_iff_eq,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one,(P.preserve i).eq]

omit [Nonempty α] in
private theorem read_W (hv : 0 < V.cT)
    (he : Commute (auxHom α _ X) (P.W^2)) : Commute (auxHom α _ X) P.W := by
  have hk := P.read_K hv he
  have hm : Commute (P.K ⊗ₖ (1:Mat (Fin d))) (auxHom α _ X) := by
    rw [commute_iff_eq,auxHom_apply,← mul_kronecker_mul,← mul_kronecker_mul,hk.eq]
  apply sub_eq_zero.mp
  refine P.no_pair _ ((hm.mul_right P.preserved).sub_right (P.preserved.mul_right hm)) ?_
  have hh := he.eq
  rw [sq] at hh
  change P.W * (auxHom α _ X * P.W - P.W * auxHom α _ X) +
    (auxHom α _ X * P.W - P.W * auxHom α _ X) * P.W = 0
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc (auxHom _ _ X) P.W P.W,hh]
  noncomm_ring

omit [Nonempty α] [NeZero d] in
private lemma vertex_parts (hc : Commute (auxHom α _ X) (P.gate u).R) :
    Commute (auxHom α _ X) (P.W^2) ∧ Commute (auxHom α _ X) (P.skewPart u) := by
  have hd : Commute (auxHom α _ X) (P.gate u).Rᴴ := by
    rw [commute_iff_eq]
    calc
      _ = (P.gate u).Rᴴ * (P.gate u).R * (auxHom α _ X * (P.gate u).Rᴴ) := by
        rw [(P.gate u).unit_left,one_mul]
      _ = _ := by
        rw [Matrix.mul_assoc,← Matrix.mul_assoc (P.gate u).R,← hc.eq,Matrix.mul_assoc (auxHom _ _ X),
          (P.gate u).unit_right,mul_one]
  have hm : Commute (auxHom α _ X) (P.L u) := by
    rw [P.normalized_L]
    exact hc.smul_right _
  have hn : Commute (auxHom α _ X) (P.L u)ᴴ := by
    rw [P.normalized_L,conjTranspose_smul]
    exact hd.smul_right _
  have hx := hm.sub_right hn
  rw [P.L_difference,commute_iff_eq,Matrix.smul_mul,Matrix.mul_smul] at hx
  have hs : Commute (auxHom α _ X) (P.skewPart u) :=
    smul_right_injective _ (by simp : (2:ℂ)*Complex.I ≠ 0) hx
  refine ⟨?_,hs⟩
  have hw := ((Commute.one_right (auxHom α (Fin d) X)).smul_right
    ((u:ℂ)^2+c s h)).sub_right (hm.sub_right (hs.smul_right Complex.I))
  have he : (((u:ℂ)^2+c s h) • (1:PairM α (Fin d))) -
      (P.L u - Complex.I • P.skewPart u) = (1/2:ℂ) • P.W^2 := by
    rw [L,skewPart,add_sub_cancel_right,sub_sub_cancel]
  rw [he,commute_iff_eq,Matrix.mul_smul,Matrix.smul_mul] at hw
  exact smul_right_injective _ (by norm_num : (1/2:ℂ) ≠ 0) hw

omit [Nonempty α] in
lemma scalar (hv : 0 < V.cT) (hc : Commute (auxHom α _ X) (P.gate u).R) :
    ∃ z : ℂ, X = z • 1 := by
  obtain ⟨hw,hs⟩ := P.vertex_parts hc
  have hc' := P.read_W hv hw
  have hy := (hc'.smul_right (u:ℂ)).sub_right hs
  rw [skewPart,sub_sub_cancel] at hy
  have hx := hc'.sub_right ((Commute.one_right _).smul_right ((h:ℂ)/2))
  rw [W,shift,add_sub_cancel_right] at hx
  have read (M : Fin N → Mat α) (hm : Commute (auxHom α _ X) (coupling V M)) (a : Fin N) :
      Commute X (M a) := by
    have he := congrArg (contract (V.T a)) hm.eq
    rw [contract_left,contract_right,contract_coupling,Matrix.mul_smul,Matrix.smul_mul] at he
    exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hv.ne') he
  exact P.connected X (read P.T hx) (read P.J hy)

theorem rigid (hv : 0 < V.cT) (hu : 32*width s h ≤ u)
    (he : vcj (P.gate u).R X = auxHom α _ Y) : ∃ z : ℂ, X = z • 1 := by
  have hz := P.remains hu he
  subst Y
  apply P.scalar hv (u:=u)
  change (P.gate u).Rᴴ * auxHom α (Fin d) X * (P.gate u).R = _ at he
  have hf := congrArg (fun M => (P.gate u).R*M) he
  simp only [← Matrix.mul_assoc,(P.gate u).unit_right,one_mul] at hf
  exact hf

end Quadratic
end Kpz.ThermalCurrent
