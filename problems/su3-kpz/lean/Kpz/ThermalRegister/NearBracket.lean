import Kpz.ThermalRegister.NearSpin

/-!
# Commutators of two nearly commuting spin couplings

Move the auxiliary coefficients into the same order in both products.
The leading bracket is then taken only on the physical spin, and
the discrepancy is proportional to an auxiliary commutator.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent.Sparse

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {R X Y : PairM α (Fin d)} {A B : Mat α} {ε C D : ℝ}

namespace NearSpin

open Quadratic

lemma bracket_atom (V : Rep G (Fin d)) (b c : Fin N) (hc : Coefficient R ε C A)
    (hd : Coefficient R ε D B) :
    NearSpin V R ε (‖G.f‖*(2*C*D)) ((A*B) ⊗ₖ adM (V.T b) (V.T c)) := by
  let H (a : Fin N) := (Complex.I * (G.f b c a:ℂ)) • (A*B)
  have hf (a : Fin N) : Coefficient R ε (‖G.f‖*(2*C*D)) (H a) := by
    refine ((hc.mul hd).smul _).mono (mul_le_mul_of_nonneg_right ?_ (hc.mul hd).nonneg)
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
    exact (norm_le_pi_norm (G.f b c) a).trans
      ((norm_le_pi_norm (G.f b) c).trans (norm_le_pi_norm G.f b))
  have he : (A * B) ⊗ₖ adM (V.T b) (V.T c) = Quadratic.coupling V H := by
    rw [ad_apply,V.comm,Quadratic.coupling]
    simp only [kronecker_smul,kron_sum,Finset.smul_sum,H,smul_kronecker,smul_smul]
  rw [he]
  exact linear V hc.scale (hf b).nonneg hf

lemma bracket_error (V : Rep G (Fin d)) (b c : Fin N)
    (he : 0 ≤ ε) (hc : 0 ≤ C) (ha : ‖adM A B‖ ≤ ε*C) :
    NearSpin V R ε (C*‖V.T‖^2) (adM A B ⊗ₖ (V.T c * V.T b)) := by
  refine error _ _ he (by positivity) ?_
  have hm : adM A B ⊗ₖ (V.T c * V.T b) =
      auxHom α (Fin d) (adM A B) * siteHom α _ (V.T c * V.T b) := by
    rw [auxHom_apply,siteHom_apply,← mul_kronecker_mul,mul_one,one_mul]
  rw [hm,← mul_assoc,sq]
  exact (norm_mul_le ..).trans (mul_le_mul ((norm_register _).trans ha)
    ((norm_siteHom _ _).trans ((norm_mul_le ..).trans (mul_le_mul (norm_le_pi_norm _ c)
      (norm_le_pi_norm _ b) (norm_nonneg _) (norm_nonneg _)))) (norm_nonneg _) (by positivity))

lemma bracket_pair (V : Rep G (Fin d)) (b c : Fin N)
    (ha : Coefficient R ε C A) (hb : Coefficient R ε C B)
    (hd : 0 ≤ D) (he : ‖adM A B‖ ≤ ε*D) :
    NearSpin V R ε (‖G.f‖*(2*C*C)+D*‖V.T‖^2)
      (adM (A ⊗ₖ V.T b) (B ⊗ₖ V.T c)) := by
  have h₀ : adM (A ⊗ₖ V.T b) (B ⊗ₖ V.T c) =
      (A*B) ⊗ₖ adM (V.T b) (V.T c) + adM A B ⊗ₖ (V.T c * V.T b) := by
    simp only [ad_apply,← mul_kronecker_mul]
    ext ⟨i,a⟩ ⟨j,e⟩
    simp only [Matrix.sub_apply,Matrix.add_apply,kronecker_apply]
    ring
  rw [h₀]
  exact (bracket_atom V b c ha hb).add (bracket_error V b c ha.scale hd he)

lemma bracket (V : Rep G (Fin d)) {H F : Fin N → Mat α}
    (hH : ∀ a, Coefficient R ε C (H a)) (hF : ∀ a, Coefficient R ε C (F a))
    (hε : 0 ≤ ε) (hd : 0 ≤ D) (he : ∀ b c, ‖adM (H b) (F c)‖ ≤ ε*D) :
    NearSpin V R ε (N*(N*(‖G.f‖*(2*C*C)+D*‖V.T‖^2)))
      (adM (Quadratic.coupling V H) (Quadratic.coupling V F)) := by
  rw [Quadratic.coupling,Quadratic.coupling,ad_sum_left]
  simp only [map_sum]
  have h := sum (S:=univ) hε (fun b _ => sum (S:=univ) hε
    (fun c _ => bracket_pair V b c (hH b) (hF c) hd (he b c)))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using h

end NearSpin

end Kpz.ThermalCurrent.Sparse

