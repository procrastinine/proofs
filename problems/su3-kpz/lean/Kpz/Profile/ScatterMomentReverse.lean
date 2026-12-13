import Kpz.Profile.ScatterMomentSource
import Kpz.Rows.ChargeLax

/-!
# The current seen from the auxiliary space

The two-site current transported to the auxiliary space is exactly a multiple of
the auxiliary charge. Retaining the matrix identity permits pairing the current
with a second cut after a row exchange.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting
open Kpz.LaxFamily Kpz.LaxChain
open scoped Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Cut

variable {N d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting N d}
  {α : Type} [Fintype α] [DecidableEq α]

private lemma triple_comm (Z Q : Matrix α α ℂ) (w : ℝ) (hz : Z * Z = (w : ℂ) • 1) :
    let D := Z * Q - Q * Z
    Z * (Z * D - D * Z) - (Z * D - D * Z) * Z = (4 * w : ℂ) • D := by
  dsimp only
  have h (A : Matrix α α ℂ) : Z * (Z * A) = (w : ℂ) • A := by
    rw [←Matrix.mul_assoc,hz,smul_mul_assoc,Matrix.one_mul]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,h,hz,mul_smul_comm,smul_mul_assoc,Matrix.mul_one]
  module

omit [NeZero d] in
lemma current_push (A : Rep S.𝔤 α) (κX c W : ℝ) (hW : 0 < W)
    (hZ : Zof A κX c * Zof A κX c = (W : ℂ) • 1) (u : ℝ) (y : Fin N → ℝ) :
    let R := Rof A κX c W u
    let Z := Zof A κX c
    let Q := (1 : Matrix α α ℂ) ⊗ₖ S.V.act y
    trR (R * ((Complex.I * ((u ^ 2 + W : ℝ)⁻¹ : ℂ)) • (Z * Q - Q * Z)) * Rᴴ) =
      ((u * (κX ^ 2 * S.V.cT * S.𝔤.Cadj) / (u ^ 2 + W) ^ 2 : ℝ) : ℂ) • A.act y := by
  have hinv := (lfOnesite N d S α A κX c W hW hZ).2.2.2.2 y
  let Z := Zof A κX c
  let Q := (1 : Matrix α α ℂ) ⊗ₖ S.V.act y
  let P := A.act y ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)
  let D := Z * Q - Q * Z
  have he : D = P * Z - Z * P := by
    change Z * (P + Q) = (P + Q) * Z at hinv
    rw [Matrix.mul_add,Matrix.add_mul] at hinv
    change Z * Q - Q * Z = _
    rw [sub_eq_sub_iff_add_eq_add,add_comm (Z * Q),hinv]
  have h₁ : trR D = 0 := by rw [show D = Z * Q - Q * Z from rfl,trR_sub,
    show Q = (1 : Matrix α α ℂ) ⊗ₖ S.V.act y from rfl,trR_one_kron_comm,sub_self]
  have h₂ : trR (D * Z - Z * D) =
      ((κX ^ 2 * S.V.cT * S.𝔤.Cadj : ℝ) : ℂ) • A.act y := by
    rw [he,show (P * Z - Z * P) * Z - Z * (P * Z - Z * P) =
      Z * (Z * P - P * Z) - (Z * P - P * Z) * Z by noncomm_ring]
    unfold Z P
    rw [trR_Zof_double_comm,A.cas_act,smul_smul,← Complex.ofReal_mul]
  have h₃ : trR (Z * (Z * D - D * Z) - (Z * D - D * Z) * Z) = 0 := by
    rw [show Z * (Z * D - D * Z) - (Z * D - D * Z) * Z = (4 * W : ℂ) • D from
      triple_comm Z Q W hZ,trR_smul,h₁,smul_zero]
  dsimp only
  rw [mul_smul_comm,smul_mul_assoc,conj_Rof' _ _ _ _ _ (by positivity),
    sandwich' _ _ _ W hZ,trR_smul,trR_smul,trR_sub,trR_sub,trR_smul,trR_smul,trR_smul,
    h₁,h₂,h₃,smul_zero,smul_zero,zero_sub,sub_zero,←neg_smul,smul_smul,smul_smul,smul_smul]
  congr 1
  push_cast
  simp only [div_eq_mul_inv,← inv_pow]
  linear_combination -(u : ℂ) * ((κX : ℂ)^2 * S.V.cT * S.𝔤.Cadj) *
    (((u : ℂ)^2 + W)⁻¹)^2 * Complex.I_sq


variable [Nonempty α]

lemma source_two (G : Gate α d) (J : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    source G (toCfg J) =
      trR (G.R * trMid (emb12 G.R * emb23 J * emb12 G.Rᴴ) * G.Rᴴ) := by
  apply source_characterization
  intro P
  let R := G.R
  let Q := P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)
  have h₁ : trace (emb23 J * ((emb12 Rᴴ * emb13 Rᴴ) * emb12 Q * (emb13 R * emb12 R)))
      = trace ((emb12 R * emb23 J * emb12 Rᴴ) * emb13 (κ := Fin d) (Rᴴ * Q * R)) := by
    rw [show emb12 (κ' := Fin d) Q = emb13 (κ := Fin d) Q from Kpz.Rows.emb12_kron_one P,
      emb13_mul,emb13_mul]
    rw [show emb23 J * ((emb12 Rᴴ * emb13 Rᴴ) * emb13 Q * (emb13 R * emb12 R))
        = (emb23 J * emb12 Rᴴ * (emb13 Rᴴ * emb13 Q * emb13 R)) * emb12 R by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h₂ (M : Matrix (α × Fin d × Fin d) (α × Fin d × Fin d) ℂ) :
      trace (M * emb13 (κ := Fin d) (Rᴴ * Q * R)) = (d : ℂ) * trace (trMid M * (Rᴴ * Q * R)) := by
    have e := trMid_emb13_mul_mul (κ := Fin d) (1 : Matrix (α × Fin d) (α × Fin d) ℂ) (Rᴴ * Q * R) M
    rw [emb13_one,Matrix.one_mul,Matrix.one_mul] at e
    rw [trace_trMid,Fintype.card_fin,e]
  have h₃ (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
      trace (X * (Rᴴ * Q * R)) = (d : ℂ) * trace (P * trR (R * X * Rᴴ)) := by
    rw [← Matrix.mul_assoc,Matrix.trace_mul_comm,
      show R * (X * (Rᴴ * Q)) = (R * X * Rᴴ) * Q by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    unfold Q
    rw [trace_kron_mul,Fintype.card_fin]
  rw [tauA,tauA,trace_site_Tb_two,auxHom_apply,h₁,h₂,h₃]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp only [Cfg,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,R]
  field_simp

variable {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]

lemma source_current (F : LaxData S ι) (hF1 : F.R1) (hF2 : F.R2) {s : ℕ} (hs : 1 ≤ s)
    [Nonempty (ι s)] (u : ℝ) (y : Fin N → ℝ) :
    source (laxGate F hF1 s hs u) ((bondOf S).jcur2 (S.V.act y)) =
      ((2 * u * F.κ / (u ^ 2 + F.W s) ^ 2 : ℝ) : ℂ) • (F.aux s).act y := by
  have hR : (laxGate F hF1 s hs u).R = Rof (F.aux s) F.κX (F.c s) (F.W s) u := rfl
  rw [jcur2_bondOf,source_two,hR,trMid_conj_cur S _ _ _ _ (hF1 s hs).1
    (hF1 s hs).2 u (hF2 s hs u) y]
  have e := current_push (F.aux s) F.κX (F.c s) (F.W s) (hF1 s hs).1 (hF1 s hs).2 u y
  dsimp only at e
  rw [e,LaxData.κ]
  congr 2
  ring

end Kpz.Profile.Cut
