module

public import Squeezing.GraphEnergy
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-!
# Truncation of the negative spectrum

If T is bounded above by one, replace eigenvalues below minus one by
minus one. This increases the quadratic form and gives a contraction S.
The decrease of the squared Frobenius norm pays for the entire increase
in the absolute diagonal sum. No lower bound on T is required.
-/

noncomputable section
namespace Squeezing.GraphEnergy
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open scoped InnerProductSpace

open Matrix Unitary

variable {N : ℕ} {T S : Mat N}

theorem trace_square (hs : T.IsSymm) : (T^2).trace = frob T := by
  rw [sq,Matrix.trace,frob]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [hs.apply i j,sq]

theorem psd_square (hs : T.IsSymm) : (T^2).PosSemidef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose T
  rwa [(Matrix.isHermitian_iff_isSymm.mpr hs).eq,←sq] at h

theorem diag_psd (hp : T.PosSemidef) : diag T = T.trace := by
  rw [diag,Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  exact abs_of_nonneg hp.diag_nonneg

theorem diag_monotone (hp : (S-T).PosSemidef) : diag S ≤ diag T + (S-T).trace := by
  rw [diag,diag,Matrix.trace,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hh := abs_add_le (T i i) ((S-T) i i)
  rw [abs_of_nonneg (hp.diag_nonneg (i:=i))] at hh
  rw [Matrix.diag_apply]
  exact le_trans (le_of_eq (by rw [Matrix.sub_apply,add_sub_cancel])) hh

def spectral (U : unitary (Mat N)) (d : Fin N → ℝ) : Mat N :=
  conjStarAlgAut ℝ _ U (diagonal d)

theorem spectral_sub (U : unitary (Mat N)) (d e : Fin N → ℝ) :
    spectral U d - spectral U e = spectral U (fun i => d i-e i) := by
  rw [spectral,spectral,spectral,←map_sub,Matrix.diagonal_sub]

theorem spectral_one (U : unitary (Mat N)) : spectral U (fun _ => 1) = 1 := by
  rw [spectral,diagonal_one,map_one]

theorem spectral_square (U : unitary (Mat N)) (d : Fin N → ℝ) :
    (spectral U d)^2 = spectral U (fun i => (d i)^2) := by
  simp only [spectral,sq,←map_mul,diagonal_mul_diagonal]

theorem spectral_psd (U : unitary (Mat N)) (d : Fin N → ℝ) :
    (spectral U d).PosSemidef ↔ ∀ i, 0 ≤ d i := by
  rw [spectral,conjStarAlgAut_apply,isUnit_coe.posSemidef_star_right_conjugate_iff,
    posSemidef_diagonal_iff]

theorem spectral_symm (U : unitary (Mat N)) (d : Fin N → ℝ) : (spectral U d).IsSymm := by
  rw [←isHermitian_iff_isSymm,isHermitian_iff_isSelfAdjoint,IsSelfAdjoint,spectral,
    ←map_star,(isHermitian_diagonal d).isSelfAdjoint]

theorem spectral_exists (hs : T.IsSymm) :
    ∃ (U : unitary (Mat N)) (d : Fin N → ℝ), T = spectral U d := by
  have hh := Matrix.isHermitian_iff_isSymm.mpr hs
  exact ⟨hh.eigenvectorUnitary,RCLike.ofReal ∘ hh.eigenvalues,hh.spectral_theorem⟩

theorem truncate (hs : T.IsSymm) (hp : (1-T).PosSemidef) :
    ∃ S : Mat N, S.IsSymm ∧ (S-T).PosSemidef ∧ (S^2-(S^2)^2).PosSemidef ∧
      (T^2-S^2-(S-T)).PosSemidef := by
  obtain ⟨U,d,rfl⟩ := spectral_exists hs
  have hd : ∀ i, d i ≤ 1 := by
    rw [←spectral_one U,spectral_sub,spectral_psd] at hp
    exact fun i => sub_nonneg.mp (hp i)
  let f i := max (-1) (d i)
  refine ⟨spectral U f,spectral_symm _ _,?_,?_,?_⟩
  · rw [spectral_sub,spectral_psd]
    exact fun i => sub_nonneg.mpr (le_max_right _ _)
  · rw [spectral_square,spectral_square,spectral_sub,spectral_psd]
    intro i
    have h : f i ≤ 1 := max_le (by norm_num) (hd i)
    have h' : -1 ≤ f i := le_max_left _ _
    have he : (f i)^2 ≤ 1 := by nlinarith
    nlinarith only [mul_nonneg (sq_nonneg (f i)) (sub_nonneg.mpr he)]
  rw [spectral_square,spectral_square,spectral_sub,spectral_sub,spectral_sub,spectral_psd]
  intro i
  rcases le_total (-1) (d i) with hi | hi
  · simp [f,max_eq_right hi]
  rw [show f i = -1 from max_eq_left hi]
  nlinarith only [hi,sq_nonneg (d i+1)]

theorem truncate_cost (hs : T.IsSymm) (hp : (1-T).PosSemidef) :
    ∃ S : Mat N, S.IsSymm ∧ (S-T).PosSemidef ∧ (S^2-(S^2)^2).PosSemidef ∧
      frob S + diag S/2 ≤ frob T + diag T/2 := by
  obtain ⟨S,hS,h₁,h₂,h₃⟩ := truncate hs hp
  have hh := h₃.trace_nonneg
  rw [trace_sub,trace_sub,trace_square hs,trace_square hS] at hh
  exact ⟨S,hS,h₁,h₂,by linarith only [h₁.trace_nonneg,diag_monotone h₁,hh]⟩

theorem symmetric_root (hp : T.PosSemidef) : ∃ S : Mat N, S.IsSymm ∧ T = S^2 := by
  obtain ⟨U,d,rfl⟩ := spectral_exists (isHermitian_iff_isSymm.mp hp.isHermitian)
  rw [spectral_psd] at hp
  refine ⟨spectral U (fun i => Real.sqrt (d i)),spectral_symm _ _,?_⟩
  rw [spectral_square]
  congr 1
  exact funext fun i => (Real.sq_sqrt (hp i)).symm

end Squeezing.GraphEnergy
