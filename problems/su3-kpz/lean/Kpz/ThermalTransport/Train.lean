import Kpz.ThermalTransport.EndCovariance

/-!
# Transport of the Hamiltonian through a row

The finite telescoping relation transfers the Hamiltonian with one
register coupling at the incoming end to the Hamiltonian with the
same coupling at the outgoing end. Taking the Hermitian part of the
coupling preserves this identity because the sweep is unitary.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport
open Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} [NeZero d]

/-- Boundary data for a finite unitary sweep. -/
structure Train (η : Bond d) (R : Gate α d) where
  C : ∀ n : ℕ, Bool → Joint α d (n+1)
  B : ℝ
  local_term : ∀ n b, Perturbation (endSite b n) (C n b) B
  slide : ∀ n, SemiconjBy R.Ug (free η α n + C n false) (free η α n + C n true)

namespace Train

section General

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U H X Y : Matrix ι ι ℂ}

def herm (A : Matrix ι ι ℂ) := ((2:ℂ)⁻¹) • (A + Aᴴ)

omit [Fintype ι] [DecidableEq ι] in
theorem herm_star (A : Matrix ι ι ℂ) : (herm A)ᴴ = herm A := by
  rw [herm,Matrix.conjTranspose_smul,Matrix.conjTranspose_add,Matrix.conjTranspose_conjTranspose,
    add_comm Aᴴ A,star_inv₀,star_ofNat]

theorem herm_le (A : Matrix ι ι ℂ) : ‖herm A‖ ≤ ‖A‖ := by
  rw [herm,norm_smul,norm_inv,Complex.norm_ofNat]
  have h := norm_add_le A Aᴴ
  rw [Matrix.l2_opNorm_conjTranspose] at h
  linarith

theorem herm_slide (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1) (hH : Hᴴ = H)
    (hs : SemiconjBy U (H+X) (H+Y)) :
    SemiconjBy U (H + herm X) (H + herm Y) := by
  have h := congrArg (fun A => U * Aᴴ * U) hs.eq
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_add,hH] at h
  rw [Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ,hU',Matrix.mul_one,
    ← Matrix.mul_assoc U Uᴴ,hU,Matrix.one_mul] at h
  have he (Z : Matrix ι ι ℂ) :
      H + herm Z = (2:ℂ)⁻¹ • ((H+Z)+(H+Zᴴ)) := by
    unfold herm
    module
  rw [he,he,SemiconjBy,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,
    hs.eq,← h]

omit [DecidableEq ι] in
theorem slide_of_tel {w : ℝ}
    (h : Complex.I • (H * U - U * H) = (w:ℂ) • (Y * U - U * X)) :
    SemiconjBy U (H + (Complex.I * (w:ℂ)) • X) (H + (Complex.I * (w:ℂ)) • Y) := by
  have e := congrArg (fun Z => Complex.I • Z) h
  rw [smul_smul,Complex.I_mul_I,neg_smul,one_smul,neg_sub,smul_smul,smul_sub] at e
  rw [SemiconjBy,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [add_comm (H*U)]
  exact sub_eq_sub_iff_add_eq_add.mp e

end General

variable {η : Bond d} {R : Gate α d} [Nonempty α]

def interaction (R : Gate α d) (w : ℝ) {n : ℕ} (i : Fin (n+1)) :=
  herm ((Complex.I * (w:ℂ)) • (R.Rg i)ᴴ)

theorem interaction_term (R : Gate α d) (w : ℝ) {n : ℕ} (i : Fin (n+1)) :
    Perturbation i (interaction R w i) |w| where
  site := by
    intro A hA
    obtain ⟨h₁,h₂⟩ := R.commute_siteHom_Rg (j := i) (Y := A) (fun a b => hA a b)
    unfold interaction herm
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_conjTranspose]
    exact ((h₂.symm.smul_left _).add_left (h₁.symm.smul_left _)).smul_left _
  herm := herm_star _
  bound := by
    unfold interaction
    refine (herm_le _).trans ?_
    have hu := Matrix.l2_opNorm_conjTranspose_mul_self (R.Rg i)
    rw [(R.Rg_unitary i).1,norm_one] at hu
    have he : ‖R.Rg i‖ = 1 := by nlinarith [norm_nonneg (R.Rg i)]
    rw [norm_smul,Matrix.l2_opNorm_conjTranspose,he,mul_one,norm_mul,
      Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]

/-- The train relation needs only the Sutherland equation. -/
theorem of_sutherland {h : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} {w : ℝ}
    (hη : η.h = toCfg h)
    (hS : Complex.I • (emb23 (ι := α) h * (emb13 (κ := Fin d) R.R * emb12 (κ' := Fin d) R.R)
        - (emb13 (κ := Fin d) R.R * emb12 (κ' := Fin d) R.R) * emb23 h)
      = (w : ℂ) • (emb12 (κ' := Fin d) R.R - emb13 (κ := Fin d) R.R)) :
    Nonempty (Train η R) := by
  refine ⟨⟨fun n b => interaction R w (endSite b n),|w|,fun n b => interaction_term _ _ _,?_⟩⟩
  intro n
  exact herm_slide R.Ug_unitary.2 R.Ug_unitary.1 (free_herm η)
    (slide_of_tel (R.tel_full η hη hS 0 n))

theorem of_gate (hs : SuthGate R η) : Nonempty (Train η R) := by
  obtain ⟨h,w,hη,hS⟩ := hs.sutherland
  exact of_sutherland hη hS

end Train
end Kpz.ThermalTransport
