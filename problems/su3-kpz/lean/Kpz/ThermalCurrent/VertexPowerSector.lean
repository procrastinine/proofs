import Kpz.ThermalRegister.SpinEnergy
import Kpz.Yangian.RootIdentity
import Kpz.Yangian.Obstruction
import Kpz.LaxFamily.SectorChain

/-!
# The Casimir on each register sector

The Casimir commutes with the conjugation action and is symmetric
for the Hilbert–Schmidt pairing. Schur's lemma therefore supplies
a real eigenvalue on each irreducible sector.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalRegister
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace PowerDual

variable (A : Rep G α) (Sec : LaxData.Sectors A.T)

lemma commutes (a : Fin N) :
    A.casL ∘ₗ adM (A.T a) = adM (A.T a) ∘ₗ A.casL := by
  refine LinearMap.ext fun X => ?_
  change (∑ b, adM (A.T b) (adM (A.T b) (adM (A.T a) X))) =
    adM (A.T a) (∑ b, adM (A.T b) (adM (A.T b) X))
  have hb (b : Fin N) : adM (A.T a) (A.T b) =
      ∑ c, (Complex.I * (G.f a b c : ℂ)) • A.T c := by
    rw [ad_apply,A.comm,Finset.smul_sum]
    simp only [smul_smul]
  conv_rhs =>
    rw [map_sum]
    arg 2
    ext b
    rw [ad_derivation,ad_derivation (A.T a),map_add,hb]
  simp only [ad_sum_left,ad_smul_left,map_sum,map_smul,Finset.sum_add_distrib]
  rw [← add_assoc,antisymm_contraction (G:=G) a
    (fun b c => adM (A.T b) (adM (A.T c) X)),zero_add]

lemma symmetric (X Y : Mat α) : pairing (A.cas X) Y = pairing X (A.cas Y) := by
  change pairing (∑ b, adM (A.T b) (adM (A.T b) X)) Y =
    pairing X (∑ b, adM (A.T b) (adM (A.T b) Y))
  rw [pairing_sum,pairing_sum']
  exact Finset.sum_congr rfl fun b _ => by
    rw [Casimir.ad_symm (A.herm b),Casimir.ad_symm (A.herm b)]

lemma real_scalar {X : Mat α} {z : ℂ} (hx : X ≠ 0) (he : A.cas X = z • X) :
    (z.re:ℂ) = z := by
  have hp := symmetric A X X
  rw [he,pairing_smul,pairing_smul'] at hp
  have hn : pairing X X ≠ 0 := by
    intro h
    have hh := re_ntr_conjTranspose_mul_self_pos X hx
    change trace (Xᴴ * X) = 0 at h
    rw [ntr,h,mul_zero,Complex.zero_re] at hh
    exact hh.false
  have hc := mul_right_cancel₀ hn hp
  rw [Complex.star_def] at hc
  exact Complex.conj_eq_iff_re.mp hc

theorem sector_casimir :
    ∃ e : Fin (Sec.k+1) → ℝ, ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X := by
  choose z hz using fun i => Sec.scalar i A.casL (commutes A)
  have he (i : Fin (Sec.k+1)) (X : Mat α) : A.cas (Sec.P i X) = z i • Sec.P i X := by
    have hh := LinearMap.congr_fun (hz i) X
    change Sec.P i (∑ b, adM (A.T b) (adM (A.T b) (Sec.P i X))) =
      z i • Sec.P i X at hh
    simp only [map_sum,Sec.P_adM,Sec.P_idem] at hh
    exact hh
  refine ⟨fun i => (z i).re,fun i X => ?_⟩
  obtain ⟨Y,hy⟩ : ∃ Y, Sec.P i Y ≠ 0 := by
    by_contra! h
    exact Sec.nonzero i (LinearMap.ext h)
  rw [real_scalar A hy (he i Y),he]


def eigenvalues : Fin (Sec.k+1) → ℝ := (sector_casimir A Sec).choose

theorem eigenvalues_spec : ∀ i X, A.cas (Sec.P i X) =
    (eigenvalues A Sec i:ℂ) • Sec.P i X :=
  (sector_casimir A Sec).choose_spec

end PowerDual
end Kpz.ThermalCurrent
