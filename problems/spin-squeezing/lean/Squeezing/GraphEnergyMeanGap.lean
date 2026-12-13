module

public import Squeezing.GraphEnergyMeanMoments

@[expose] public section

/-!
# Spectral gaps for the entropy comparison

The matrix inequality I−P ≥ c(I−Π) is the only gap estimate needed
to test the order parameter by both signs of a uniform perturbation.
It follows from an upper spectral bound on the centered matrix,
with no lower bound on its eigenvalues.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {P : Mat N} {a b c : ℝ}

def Gap (P : Mat N) (c : ℝ) :=
  ((1-c) • (1:Mat N) - (P-c • uniform N)).PosSemidef

theorem zero_regular (h : Regular P c) (hc : 0 ≤ c) : Regular P 0 := by
  refine ⟨h.symm,h.rows,h.hollow,fun i j _ => ?_⟩
  rw [zero_div]
  exact h.nonneg hc i j

theorem pointwise_gap (h : Regular P c) (hn : 0 < N) : Gap P c := by
  apply laplacian (h.symm.sub ((uniform_symm N).smul c))
  · intro i
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,
      ←Finset.mul_sum,h.rows,uniform_rows hn,mul_one]
  intro i j hij
  rw [Matrix.sub_apply,sub_nonneg,Matrix.smul_apply,smul_eq_mul,uniform_apply,←div_eq_mul_inv]
  exact h.edge i j hij

theorem transverse_psd (hn : 0 < N) : (1-uniform N).PosSemidef := by
  have hh := psd_square (Matrix.isSymm_one.sub (uniform_symm N))
  rw [sq,sub_mul,one_mul,mul_sub,mul_one,uniform_square hn,sub_self,sub_zero] at hh
  exact hh

theorem spectral_gap (hn : 0 < N) (h : Upper (P-uniform N) (1-c)) : Gap P c := by
  let D := uniform N
  let S := 1-D
  let W := P-D
  have h₁ : W * D = 0 := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply,D,uniform_apply,←Finset.sum_mul,
      show ∑ k, W i k = 0 from h.center i,zero_mul,Matrix.zero_apply]
  have h₂ : D * W = 0 := by
    have hh := congrArg Matrix.transpose h₁
    have hs : W.IsSymm := h.symm
    rwa [Matrix.transpose_mul,(uniform_symm N).eq,hs.eq,Matrix.transpose_zero] at hh
  have hS : S.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (uniform_symm N))
  have hid : S*S=S := by
    rw [show S = 1-uniform N from rfl,sub_mul,one_mul,mul_sub,mul_one,
      uniform_square hn,sub_self,sub_zero]
  have hl : S*W=W := by rw [show S=1-D from rfl,sub_mul,one_mul,h₂,sub_zero]
  have hr : W*S=W := by rw [show S=1-D from rfl,mul_sub,mul_one,h₁,sub_zero]
  have ht := h.bound.mul_mul_conjTranspose_same S
  change (S*((1-c) • (1:Mat N)-W)*Matrix.conjTranspose S).PosSemidef at ht
  rw [hS.eq,mul_sub S ((1-c) • (1:Mat N)) W,Matrix.mul_smul,mul_one,hl,
    sub_mul ((1-c) • S) W S,Matrix.smul_mul,hid,hr] at ht
  unfold Gap
  convert ht using 1
  unfold S W D
  rw [smul_sub,sub_smul (1:ℝ) c (uniform N),one_smul]
  abel

theorem Gap.perturb (h : Gap P c) (hn : 0 < N) (ha : 0 ≤ a) (hb : -a*c ≤ b) :
    ((a+b) • (1:Mat N) - (a • P + b • uniform N)).PosSemidef := by
  unfold Gap at h
  have hp := h.smul ha
  have hh := hp.add ((transverse_psd hn).smul (show 0 ≤ a*c+b by linarith only [hb]))
  convert hh using 1
  simp only [smul_sub,smul_smul,mul_one,sub_smul,add_smul]
  abel

end Squeezing.GraphEnergy.MeanField
