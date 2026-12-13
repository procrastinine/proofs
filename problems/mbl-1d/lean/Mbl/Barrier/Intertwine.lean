module

public import Mbl.Grain.Filter
public import Mbl.Memory.Sign

/-!
# A dimension independent estimate for separated spectral signs

For two Hamiltonians the sign on either side is chosen in its own
eigenbasis. If the choices agree whenever the levels are near, the
change in sign is bounded by the change in the Hamiltonian. The same
inequality with a matrix between the systems controls commutators.
-/

@[expose] public section
noncomputable section

namespace Mbl.Barrier

open Matrix Mbl.Memory Mbl.Grain
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Q T U : Matrix ι ι ℂ} {E : ι → ℝ} {w : ℝ} {x : ι → ℂ}

variable {V K S : Matrix ι ι ℂ} {F s t : ι → ℝ}

lemma mixed_basis (hU : U ∈ unitary (Matrix ι ι ℂ)) (hV : V ∈ unitary (Matrix ι ι ℂ))
    (hS : coords U S = realDiag s) (hT : coords V T = realDiag t)
    (A : Matrix ι ι ℂ) :
    star U * (S * A - A * T) * V =
      realDiag s * (star U * A * V) - (star U * A * V) * realDiag t := by
  rw [← hS, ← hT, coords, coords, mul_sub, sub_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U, (Unitary.mem_iff.mp hU).2, one_mul,
    ← Matrix.mul_assoc V, (Unitary.mem_iff.mp hV).2, one_mul]

theorem intertwine (hU : U ∈ unitary (Matrix ι ι ℂ)) (hV : V ∈ unitary (Matrix ι ι ℂ))
    (hE : coords U H = realDiag E) (hF : coords V K = realDiag F)
    (hS : coords U S = realDiag s) (hT : coords V T = realDiag t)
    (hs : S ∈ unitary (Matrix ι ι ℂ)) (ht : T ∈ unitary (Matrix ι ι ℂ))
    (hw : 0 < w) (hag : ∀ i j, |E i - F j| < w → s i = t j)
    (A : Matrix ι ι ℂ) :
    ‖S * A - A * T‖ ≤ 33/w * ‖H * A - A * K‖ := by
  have h₀ (i j : ι) (hd : |E i - F j| < w) : (star U * (S * A - A * T) * V) i j = 0 := by
    rw [mixed_basis hU hV hS hT, Matrix.sub_apply, realDiag, realDiag, diagonal_mul,
      mul_diagonal, hag i j hd, mul_comm, sub_self]
  have h := pair_filter hU hV hE hF hw h₀
  have h₁ : H * S = S * H := by
    apply coords_injective hU
    rw [coords_mul hU, coords_mul hU, hE, hS]
    simp [realDiag, diagonal_mul_diagonal, mul_comm]
  have h₂ : K * T = T * K := by
    apply coords_injective hV
    rw [coords_mul hV, coords_mul hV, hF, hT]
    simp [realDiag, diagonal_mul_diagonal, mul_comm]
  have he : H * (S*A - A*T) - (S*A - A*T)*K =
      S*(H*A-A*K) - (H*A-A*K)*T := by
    simp only [mul_sub, sub_mul, ← Matrix.mul_assoc, h₁]
    rw [Matrix.mul_assoc A T K, ← h₂, ← Matrix.mul_assoc A K T]
    abel
  rw [he] at h
  have hb := norm_sub_le (S*(H*A-A*K)) ((H*A-A*K)*T)
  rw [CStarRing.norm_mem_unitary_mul _ hs, CStarRing.norm_mul_mem_unitary _ ht] at hb
  linarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 33/w)]

theorem clipped_transfer (hU : U ∈ unitary (Matrix ι ι ℂ)) (hV : V ∈ unitary (Matrix ι ι ℂ))
    (hE : coords U H = realDiag E) (hF : coords V K = realDiag F)
    (hs : ∀ i, s i * s i = 1) (ht : ∀ i, t i * t i = 1)
    (hw : 0 < w) (hag : ∀ i j, |E i - F j| < w → s i = t j)
    (A : Matrix ι ι ℂ) :
    ‖dressed U s * A - A * dressed V t‖ ≤ 33/w * ‖H * A - A * K‖ :=
  intertwine hU hV hE hF (coords_dressed hU s) (coords_dressed hV t)
    (unitary_of_sign (dressed_hermitian _ _) (dressed_sq hU hs))
    (unitary_of_sign (dressed_hermitian _ _) (dressed_sq hV ht)) hw hag A

end Mbl.Barrier
