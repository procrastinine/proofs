import Kpz.ThermalRegister.SpinFrameMean

/-!
# Compression of invariant products to one register line

Averaged over a full sector frame, the partial trace of the squared
opposite-band transition commutes with every register generator.
Thus a single line recovers the whole trace, up to the dimension
of the register.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {B : Rep S.𝔤 (Fin N)}

variable {β : Type} [Fintype β] [DecidableEq β]

lemma projection_left {P : Matrix β β ℂ} (hp : Pᴴ=P) (hi : P*P=P)
    (U : Matrix β β ℂ) : hn (P*U)^2 ≤ hn U^2 := by
  have ht : ip (P*U) U = hn (P*U)^2 := by
    rw [← ip_self,ip_left,ip_left,hp,← Matrix.mul_assoc,hi]
  have he := sq_nonneg (hn (P*U - U))
  rw [sq_sub,ht] at he
  linarith

lemma projection_right {P : Matrix β β ℂ} (hp : Pᴴ=P) (hi : P*P=P)
    (U : Matrix β β ℂ) : hn (U*P)^2 ≤ hn U^2 := by
  have ht : ip (U*P) U = hn (U*P)^2 := by
    rw [← ip_self,ip_right,ip_right,hp,Matrix.mul_assoc,hi]
  have he := sq_nonneg (hn (U*P - U))
  rw [sq_sub,ht] at he
  linarith

lemma frame_energy {J : Type} [Fintype J] (U : J → Matrix β β ℂ) (V : Matrix β β ℂ) :
    ∑ j, hn (U j * V)^2 = ip V ((∑ j, (U j)ᴴ*U j) * V) := by
  simp only [← ip_self,Finset.sum_mul,ip_sum']
  exact sum_congr rfl fun j _ => by rw [ip_left,Matrix.mul_assoc]

lemma frame_energy_aux (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1))
    (V : PairM α β) :
    ∑ p : α × α, hn (auxHom α β (Sec.P i (unit p)) * V)^2 =
      intensity (A:=A) Sec i * hn V^2 := by
  rw [frame_energy]
  have ht := frame_one (A:=A) Sec i
  rw [frame_apply] at ht
  simp only [Matrix.mul_one] at ht
  simp only [conjTranspose_auxHom,← map_mul,← map_sum,ht,map_smul,map_one,
    smul_mul_assoc,Matrix.one_mul,ip_scale',ip_self]

lemma frame_encode (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1))
    (L D : PairM α β) :
    ∑ p : α × α, (L * auxHom α β (Sec.P i (unit p)) * D)ᴴ *
      (L * auxHom α β (Sec.P i (unit p)) * D) =
        Dᴴ * liftedFrame (A:=A) Sec i (Lᴴ*L) * D := by
  simp only [lifted_apply,conjTranspose_mul,conjTranspose_auxHom,Finset.mul_sum,
    Finset.sum_mul,Matrix.mul_assoc]

lemma lifted_invariant (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1))
    (V : Rep S.𝔤 β) {Z : PairM α β}
    (hz : ∀ b, Commute Z (siteL A b + siteR V b)) (b : Fin N) :
    Commute (liftedFrame (A:=A) Sec i Z) (siteL A b + siteR V b) := by
  have ht : adM (siteL A b + siteR V b) Z = 0 := sub_eq_zero.mpr (hz b).symm.eq
  have hh := lifted_covariant Sec i V b Z
  rw [ht,map_zero,ad_apply] at hh
  exact (sub_eq_zero.mp hh.symm).symm

lemma invariant_trace (V : Rep S.𝔤 β) {Z : PairM α β}
    (hz : ∀ b, Commute Z (siteL A b + siteR V b)) :
    ∃ c : ℂ, trR Z = c • 1 := by
  apply A.irred
  intro b
  have ht := congrArg trR (hz b).eq
  simp only [siteL,siteR,add_mul,mul_add,trR_add,trR_kron_mul,trR_mul_kron,
    trR_one_kron_comm] at ht
  exact add_right_cancel ht

lemma line_trace (V : Rep S.𝔤 β) {Z : PairM α β}
    (hz : ∀ b, Commute Z (siteL A b + siteR V b))
    {H : Matrix α α ℂ} (hh : Hᴴ = H) (hi : H*H = H) (ht : trace H = 1) :
    (trace Z).re = Fintype.card α * ip (auxHom α β H) (Z * auxHom α β H) := by
  obtain ⟨c,hc⟩ := invariant_trace V hz
  rw [trace_eq_card_mul_trR,hc,trace_smul,trace_one,smul_eq_mul,ip,pairing,
    conjTranspose_auxHom,hh,← Matrix.mul_assoc,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,← map_mul,hi,auxHom_apply,trace_kron_mul,hc,mul_smul_comm,
    Matrix.mul_one,trace_smul,ht,smul_eq_mul,mul_one,← Complex.re_ofReal_mul,
    Complex.ofReal_natCast]
  congr 1
  ring

lemma frame_line (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1))
    (V : Rep S.𝔤 β) {L D : PairM α β}
    (hl : ∀ b, Commute L (siteL A b + siteR V b)) (hl' : Lᴴ=L)
    (hd : ∀ b, Commute D (siteL A b + siteR V b)) (hd' : Dᴴ=D)
    {H : Matrix α α ℂ} (hh : Hᴴ = H) (hi : H*H = H) (ht : trace H = 1) :
    ∑ p : α × α, hn (L * auxHom α β (Sec.P i (unit p)) * D)^2 =
      Fintype.card α * ∑ p : α × α,
        hn (L * auxHom α β (Sec.P i (unit p)) * D * auxHom α β H)^2 := by
  rw [frame_energy _ (auxHom α β H),frame_encode (A:=A) Sec i L D]
  simp_rw [hn_sq]
  rw [← Complex.re_sum,← Matrix.trace_sum,frame_encode (A:=A) Sec i L D,hl',hd']
  refine line_trace (A:=A) V ?_ hh hi ht
  intro b
  exact ((hd b).mul_left
    (lifted_invariant Sec i V (fun a => (hl a).mul_left (hl a)) b)).mul_left (hd b)

end Casimir

end Kpz.ThermalRegister
