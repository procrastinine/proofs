module

public import Squeezing.GraphEnergyCoercive

@[expose] public section

/-!
# Symmetric stochastic couplings

The least off-diagonal bond controls the gap above the nonuniform
modes. We only require a lower bound off the diagonal because the
diagonal cancels from the Dirichlet form. The lower spectral bound
follows separately from the signless Laplacian.
-/

noncomputable section
namespace Squeezing.GraphEnergy
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open scoped InnerProductSpace

variable {N : ℕ} {P T U : Mat N} {c a b : ℝ}

structure Regular (P : Mat N) (c : ℝ) : Prop where
  symm : P.IsSymm
  rows : ∀ i, ∑ j, P i j = 1
  hollow : ∀ i, P i i = 0
  edge : ∀ i j, i ≠ j → c/N ≤ P i j

theorem uniform_rows (hn : 0 < N) (i : Fin N) : ∑ j, uniform N i j = 1 := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  simp only [uniform_apply,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_inv_cancel₀ hn'.ne']

theorem uniform_psd (hn : 0 < N) : (uniform N).PosSemidef := by
  have hh := psd_square (uniform_symm N)
  rwa [sq,uniform_square hn] at hh

theorem weighted_mean (h : U.IsSymm) (hr : ∀ i, ∑ j, U i j = b) (v : Fin N → ℝ) :
    ∑ i, ∑ j, U i j*((v i)^2+(v j)^2)/2 = ∑ i, b*(v i)^2 := by
  have hh : ∑ i, ∑ j, U i j * (v i)^2 = ∑ i, b * (v i)^2 := by
    simp only [←Finset.sum_mul,hr]
  have ht : ∑ i, ∑ j, U i j * (v j)^2 = ∑ i, b * (v i)^2 := by
    rw [Finset.sum_comm,←hh]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h.apply i j]
  simp only [mul_add,←Finset.sum_div,Finset.sum_add_distrib,hh,ht]
  ring

theorem matrix_comparison (hT : T.IsSymm) (hU : U.IsSymm) (hr : ∀ i, ∑ j, U i j = b)
    (h : ∀ (v : Fin N → ℝ) (i j), v i*(T i j*v j) ≤ U i j*((v i)^2+(v j)^2)/2) :
    (b • (1:Mat N) - T).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_one.smul b).sub hT),?_⟩
  intro v
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => h v i j
  rw [weighted_mean hU hr] at hh
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,sub_nonneg]
  simp only [star_trivial,dotProduct,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,
    Finset.mul_sum]
  refine hh.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  ring

theorem laplacian (h : T.IsSymm) (hr : ∀ i, ∑ j, T i j = b)
    (hn : ∀ i j, i ≠ j → 0 ≤ T i j) :
    (b • (1:Mat N) - T).PosSemidef := by
  apply matrix_comparison h h hr
  intro v i j
  by_cases he : i = j
  · subst i; exact le_of_eq (by ring)
  linarith only [mul_nonneg (hn i j he) (sq_nonneg (v i-v j))]

theorem Regular.nonneg (h : Regular P c) (hc : 0 ≤ c) (i j : Fin N) : 0 ≤ P i j := by
  by_cases he : i = j
  · rw [he,h.hollow]
  exact (div_nonneg hc (Nat.cast_nonneg N)).trans (h.edge i j he)

theorem Regular.signless (h : Regular P c) (hc : 0 ≤ c) : (1+P).PosSemidef := by
  have hh : ((1:ℝ) • (1:Mat N) - (-P)).PosSemidef := by
    apply matrix_comparison h.symm.neg h.symm h.rows
    intro v i j
    rw [Matrix.neg_apply]
    linarith only [mul_nonneg (h.nonneg hc i j) (sq_nonneg (v i+v j))]
  rwa [one_smul,sub_neg_eq_add] at hh

theorem Regular.center (h : Regular P c) (hn : 0 < N) :
    ∀ i, ∑ j, (P-uniform N) i j = 0 := by
  intro i
  simp only [Matrix.sub_apply,Finset.sum_sub_distrib,h.rows,uniform_rows hn,sub_self]

theorem Regular.gap (h : Regular P c) (hn : 0 < N) (hc : c ≤ 1) :
    Upper (P-uniform N) (1-c) := by
  refine ⟨h.symm.sub (uniform_symm N),h.center hn,?_⟩
  have hh : ((1-c) • (1:Mat N) - (P-c • uniform N)).PosSemidef := by
    apply laplacian (h.symm.sub ((uniform_symm N).smul c))
    · intro i
      simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,
        ←Finset.mul_sum,h.rows,uniform_rows hn,mul_one]
    intro i j hij
    rw [Matrix.sub_apply,sub_nonneg,Matrix.smul_apply,smul_eq_mul,uniform_apply,←div_eq_mul_inv]
    exact h.edge i j hij
  have he := hh.add ((uniform_psd hn).smul (sub_nonneg.mpr hc))
  rw [sub_smul (1:ℝ) c (uniform N),one_smul] at he
  convert he using 1
  abel

theorem Regular.low (h : Regular P c) (hn : 0 < N) (hc : 0 ≤ c) :
    Upper (-(P-uniform N)) 1 := by
  refine ⟨(h.symm.sub (uniform_symm N)).neg,?_,?_⟩
  · intro i
    simp only [Matrix.neg_apply,Finset.sum_neg_distrib,h.center hn,neg_zero]
  let D := uniform N
  have h₁ : P*D = D := by
    apply Matrix.ext
    intro i j
    simp only [D,Matrix.mul_apply,uniform_apply,←Finset.sum_mul,h.rows,one_mul]
  have h₂ : D*P = D := by
    have he := congrArg Matrix.transpose h₁
    rwa [Matrix.transpose_mul,(uniform_symm N).eq,h.symm.eq] at he
  have hs : (1-D).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (uniform_symm N))
  have ht := (h.signless hc).mul_mul_conjTranspose_same (1-D)
  have h₃ : D*D = D := uniform_square hn
  rw [hs.eq,sub_mul,one_mul,mul_add D 1 P,mul_one,h₂,
    mul_sub (1+P-(D+D)) 1 D,mul_one,sub_mul,add_mul,add_mul,one_mul,h₁,h₃] at ht
  rw [one_smul,sub_neg_eq_add]
  convert ht.add (uniform_psd hn) using 1
  unfold D
  abel

theorem Upper.mono (h : Upper T a) (hab : a ≤ b) : Upper T b := by
  refine ⟨h.symm,h.center,?_⟩
  have hh := h.bound.add ((Matrix.PosSemidef.one (n:=Fin N) (R:=ℝ)).smul (sub_nonneg.mpr hab))
  rw [sub_smul] at hh
  convert hh using 1
  abel

theorem Upper.scale (h : Upper T a) (hb : 0 ≤ b) : Upper (b • T) (b*a) := by
  refine ⟨h.symm.smul _,?_,?_⟩
  · intro i
    simp only [Matrix.smul_apply,smul_eq_mul,←Finset.mul_sum,h.center,mul_zero]
  have hh := h.bound.smul hb
  rwa [smul_sub,smul_smul] at hh

theorem Regular.bounds (h : Regular P c) (hn : 0 < N) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    Bounded (P-uniform N) 1 :=
  ⟨(h.gap hn hc').mono (sub_le_self _ hc),h.low hn hc⟩

end Squeezing.GraphEnergy
