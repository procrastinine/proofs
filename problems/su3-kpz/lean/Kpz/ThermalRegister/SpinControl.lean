import Kpz.ThermalRegister.SpinReflection

/-!
# Dimension-independent Hilbert--Schmidt estimates

A Cauchy--Schwarz estimate for sums of right products with site
generators uses only their quadratic Casimir. This also bounds
left multiplication by the mixed Casimir and the total change
in the register derivative.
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

lemma ip_upper (X Y : Matrix ι ι ℂ) : ip X Y ≤ hn X * hn Y := re_trace_le _ _

lemma ip_lower (X Y : Matrix ι ι ℂ) : -ip X Y ≤ hn X * hn Y := by
  simpa only [ip,pairing,conjTranspose_neg,neg_mul,trace_neg,Complex.neg_re,hn_neg]
    using ip_upper (-X) Y

lemma ip_sq (X Y : Matrix ι ι ℂ) : ip X Y ^ 2 ≤ hn X^2 * hn Y^2 := by
  rw [← mul_pow,← sq_abs (ip _ _)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨neg_le.mp (ip_lower X Y), ip_upper X Y⟩) _

lemma right_cauchy (hj : ∀ b, (J b)ᴴ = J b) (h : ∑ b, J b * J b = (c:ℂ) • 1)
    (V : Fin N → Matrix ι ι ℂ) :
    hn (∑ b, V b * J b)^2 ≤ c * ∑ b, hn (V b)^2 := by
  let L := ∑ b, V b * J b
  have h₁ : hn L^2 ≤ ∑ b, hn (V b) * hn (L * J b) := by
    rw [← ip_self]
    change ip (∑ b, V b * J b) L ≤ _
    rw [ip_sum]
    exact sum_le_sum fun b _ => by rw [ip_right,hj]; exact ip_upper _ _
  have h₂ := (pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun b => hn (V b)) (fun b => hn (L * J b)))
  rw [right_sum hj h] at h₂
  by_cases h₀ : hn L = 0
  · have hc : 0 ≤ c ∨ (∀ b, V b = 0) := by
      by_cases hv : ∀ b, V b = 0
      · exact Or.inr hv
      push Not at hv
      obtain ⟨b,hb⟩ := hv
      have hp : 0 < hn (V b) := lt_of_le_of_ne (hn_nonneg _) (fun e => hb (hn_eq_zero e.symm))
      exact Or.inl (nonneg_of_mul_nonneg_left
        ((right_sum hj h (V b)) ▸ sum_nonneg fun _ _ => sq_nonneg _) (sq_pos_of_pos hp))
    change hn L^2 ≤ _
    rw [h₀,zero_pow two_ne_zero]
    rcases hc with hc | hc
    · exact mul_nonneg hc (sum_nonneg fun _ _ => sq_nonneg _)
    simp [hc,hn]
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero h₀)
  change hn L^2 * hn L^2 ≤ _
  rw [← sq]
  exact h₂.trans_eq (by ring)

variable [Nonempty α] [NeZero d]

lemma right_herm (S : Setting N d) (b : Fin N) :
    (siteR (ι:=α) S.V b)ᴴ = siteR S.V b := by
  rw [siteR,conjTranspose_kronecker,S.V.herm,conjTranspose_one]

lemma site_square (S : Setting N d) :
    ∑ b, siteR (ι:=α) S.V b * siteR S.V b = ((N*S.V.cT:ℝ):ℂ) • 1 := by
  change ∑ b, siteHom α _ (S.V.T b) * siteHom α _ (S.V.T b) = _
  simp only [← map_mul,← map_sum,generator_casimir,map_smul,map_one]

lemma register_square (A : Rep S.𝔤 α) :
    ∑ b, siteL (κ:=ι) A b * siteL A b = ((N*A.cT:ℝ):ℂ) • 1 := by
  change ∑ b, auxHom α _ (A.T b) * auxHom α _ (A.T b) = _
  simp only [← map_mul,← map_sum,generator_casimir,map_smul,map_one]

lemma mixed_right (A : Rep S.𝔤 α) (Y : PairM α (Fin d)) :
    hn (Y * Xof A)^2 ≤ N*S.V.cT*(N*A.cT)*hn Y^2 := by
  have he : Y * Xof A = ∑ b, Y * siteL A b * siteR S.V b := by
    simp only [Xof,siteL,siteR,Matrix.mul_assoc,← mul_kronecker_mul,Matrix.mul_one,
      Matrix.one_mul,Finset.mul_sum]
  rw [he,mul_assoc]
  exact (right_cauchy (right_herm S) (site_square S) (fun b => Y * siteL A b)).trans_eq
    (by rw [right_sum (left_herm A) (register_square A)])

lemma mixed_left (A : Rep S.𝔤 α) (Y : PairM α (Fin d)) :
    hn (Xof A * Y)^2 ≤ N*S.V.cT*(N*A.cT)*hn Y^2 := by
  have he (Z : PairM α (Fin d)) : hn Zᴴ^2 = hn Z^2 := by
    rw [hn_sq,hn_sq,conjTranspose_conjTranspose,Matrix.trace_mul_comm]
  rw [← he (Xof A * Y),conjTranspose_mul,Xof_herm,← he Y]
  exact mixed_right _ _

lemma change_bound (R : Gate α d) (S : Setting N d) (Y : Matrix α α ℂ) :
    ∑ b, hn (change R S.V Y b)^2 ≤
      4*(N*S.V.cT)*hn (adM R.R (auxHom α _ Y))^2 := by
  have he (b : Fin N) :
      change R S.V Y b = push R (adM (siteR S.V b) (vcj R.R Y - auxHom α _ Y)) := by
    have hz : adM (siteR S.V b) (auxHom α _ Y) = 0 :=
      sub_eq_zero.mpr (aux_site_comm _ _).symm
    rw [map_sub,hz,sub_zero,push_ad,push_vcj,change,moved]
  have hh : hn (vcj R.R Y - auxHom α _ Y) = hn (adM R.R (auxHom α _ Y)) := by
    have hh' : vcj R.R Y - auxHom α _ Y = -(R.Rᴴ * adM R.R (auxHom α _ Y)) := by
      rw [ad_apply,mul_sub,← Matrix.mul_assoc,R.unit_left,Matrix.one_mul,
        ← Matrix.mul_assoc,neg_sub,vcj_apply,auxHom_apply]
    rw [hh',hn_neg,hn_mul_unitary_left R.unit_right]
  simp_rw [he,push_hn]
  rw [← hh]
  exact energy_bound (right_herm S) (site_square S) _

end Casimir

end Kpz.ThermalRegister
