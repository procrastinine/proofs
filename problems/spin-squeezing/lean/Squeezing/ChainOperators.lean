module

public import Squeezing.Exchange
public import Squeezing.PermutationGap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Tactic

@[expose] public section


/-! # Finite spin-chain operators on the actual qubit Hilbert space

`exchangeH` is the open-chain isotropic exchange penalty Σ(I−SWAP).
`zz` is the sum of the nearest-neighbor SᶻSᶻ couplings. Each spin operator
uses the spin-1/2 normalization. A Hamiltonian fixed in laboratory time is
`chainH n ε`, with N = n+2 sites. -/
namespace Squeezing.ChainOperators
open scoped BigOperators InnerProductSpace
open Exchange PermutationGap
noncomputable section

abbrev Space (N : ℕ) := EuclideanSpace ℂ (Config N)
abbrev Op (N : ℕ) := Space N →L[ℂ] Space N

/-- Permuting the qubit sites gives a unitary of the full Hilbert space. -/
def sitePerm {N : ℕ} (p : Equiv.Perm (Fin N)) : Equiv.Perm (Config N) where
  toFun x i := x (p.symm i)
  invFun x i := x (p i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

def permute {N : ℕ} (p : Equiv.Perm (Fin N)) : Space N ≃ₗᵢ[ℂ] Space N :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (sitePerm p)

@[simp] theorem permute_apply {N : ℕ} (p : Equiv.Perm (Fin N)) (v : Space N) (x : Config N) :
    permute p v x = v (fun i => x (p i)) := rfl

@[simp] theorem permute_one {N : ℕ} (v : Space N) : permute 1 v = v := rfl

theorem permute_mul {N : ℕ} (p q : Equiv.Perm (Fin N)) (v : Space N) :
    permute (p*q) v = permute p (permute q v) := rfl

def swapOp {N : ℕ} (i : Fin (N-1)) : Op N :=
  (permute (pathSwap i)).toLinearIsometry.toContinuousLinearMap

@[simp] theorem swapOp_apply {N : ℕ} (i : Fin (N-1)) (v : Space N) :
    swapOp i v = permute (pathSwap i) v := rfl

theorem swap_involution {N : ℕ} (i : Fin (N-1)) (v : Space N) : swapOp i (swapOp i v) = v := by
  apply PiLp.ext
  intro x
  change v (fun j => x (pathSwap i (pathSwap i j))) = v x
  apply congrArg (fun y : Config N => v y)
  funext j
  apply congrArg x
  exact Equiv.swap_apply_self _ _ _

theorem swap_symmetric {N : ℕ} (i : Fin (N-1)) (v w : Space N) :
    ⟪swapOp i v,w⟫_ℂ = ⟪v,swapOp i w⟫_ℂ := by
  have h := (permute (pathSwap i)).inner_map_map v (swapOp i w)
  change ⟪swapOp i v,swapOp i (swapOp i w)⟫_ℂ = _ at h
  rwa [swap_involution] at h

def exchangeH (N : ℕ) : Op N := ∑ i : Fin (N-1), (ContinuousLinearMap.id ℂ (Space N) - swapOp i)

theorem exchange_symmetric {N : ℕ} (v w : Space N) :
    ⟪exchangeH N v,w⟫_ℂ = ⟪v,exchangeH N w⟫_ℂ := by
  simp only [exchangeH, sum_apply, sub_apply,
    ContinuousLinearMap.id_apply, sum_inner, inner_sum, inner_sub_left, inner_sub_right,
    swap_symmetric]

/-- The quadratic form of the exchange Hamiltonian is precisely the path's
sum of squared adjacent-swap displacements. -/
theorem exchange_dirichlet {N : ℕ} (v : Space N) :
    (⟪v,exchangeH N v⟫_ℂ).re = PathGap.energy (fun i : Fin (N-1) => permute (pathSwap i)) v := by
  classical
  simp only [exchangeH, sum_apply, sub_apply,
    ContinuousLinearMap.id_apply, inner_sum, inner_sub_right, Complex.re_sum, Complex.sub_re]
  unfold PathGap.energy
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), (permute _).norm_map]
  change (⟪v,v⟫_ℂ).re - (⟪v,permute (pathSwap i) v⟫_ℂ).re = _
  have h := @norm_sq_eq_re_inner ℂ (Space N) _ _ _ v
  change ‖v‖^2 = (⟪v,v⟫_ℂ).re at h
  change _ = (‖v‖^2 - 2*(⟪v,permute (pathSwap i) v⟫_ℂ).re + ‖v‖^2)/2
  linarith

/-- Uniform finite-size form gap on the actual qubit Hilbert space. -/
theorem exchange_gap {N : ℕ} (hN : 0 < N) (v : Space N) :
    ‖PathGap.offAverage (fun g : Equiv.Perm (Fin N) => (permute g : Space N → Space N)) v‖^2 /
      (2*(N:ℝ)^4) ≤ (⟪v,exchangeH N v⟫_ℂ).re := by
  rw [exchange_dirichlet]
  apply permutation_gap hN _ permute_one permute_mul
  intro i x y
  rw [← map_sub, (permute _).norm_map]

/-- Diagonal operators in the z-basis. -/
def diagonal {N : ℕ} (f : Config N → ℂ) : Op N :=
  (show Space N →ₗ[ℂ] Space N from
    { toFun := fun v => WithLp.toLp 2 (fun x => f x * v x)
      map_add' := by intro v w; apply PiLp.ext; intro x; exact mul_add ..
      map_smul' := by intro c v; apply PiLp.ext; intro x; exact mul_left_comm .. }).toContinuousLinearMap

@[simp] theorem diagonal_apply {N : ℕ} (f : Config N → ℂ) (v : Space N) (x : Config N) :
    diagonal f v x = f x * v x := rfl

theorem diagonal_norm {N : ℕ} (f : Config N → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x, ‖f x‖ ≤ C) : ‖diagonal f‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [diagonal_apply, norm_mul, mul_pow]
  gcongr
  exact h x

theorem diagonal_symmetric {N : ℕ} (f : Config N → ℂ) (h : ∀ x, star (f x) = f x) (v w : Space N) :
    ⟪diagonal f v,w⟫_ℂ = ⟪v,diagonal f w⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro x _
  change w x * star (f x * v x) = (f x * w x) * star (v x)
  rw [star_mul, h]; ring

def zz (n : ℕ) : Op (n+2) := diagonal (bonds n)

def chainH (n : ℕ) (ε : ℝ) : Op (n+2) := exchangeH (n+2) + (ε:ℂ) • zz n

theorem zz_symmetric (n : ℕ) (v w : Space (n+2)) : ⟪zz n v,w⟫_ℂ = ⟪v,zz n w⟫_ℂ := by
  apply diagonal_symmetric
  intro x
  simp only [bonds, star_sum, star_mul]
  apply Finset.sum_congr rfl
  intro i _
  unfold z
  split <;> split <;> norm_num

theorem chain_symmetric (n : ℕ) (ε : ℝ) (v w : Space (n+2)) :
    ⟪chainH n ε v,w⟫_ℂ = ⟪v,chainH n ε w⟫_ℂ := by
  simp only [chainH, add_apply, smul_apply,
    inner_add_left, inner_add_right, exchange_symmetric]
  apply congrArg (_ + ·)
  rw [inner_smul_left (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ), zz_symmetric]
  simp

theorem zz_norm (n : ℕ) : ‖zz n‖ ≤ (n+1:ℕ)/4 := by
  apply diagonal_norm _ _ (by positivity)
  intro x
  unfold bonds
  calc
    _ ≤ ∑ i : Fin (n+1), ‖z x i.castSucc * z x i.succ‖ := norm_sum_le ..
    _ = _ := by
      have he (i : Fin (n+1)) : ‖z x i.castSucc * z x i.succ‖ = (1:ℝ)/4 := by
        rw [norm_mul]; unfold z; split <;> split <;> norm_num
      simp_rw [he]; simp; ring

/-- Every symmetric amplitude is an exact zero-energy state of isotropic exchange. -/
theorem exchange_kills_symmetric {N : ℕ} (v : Space N) (hv : Symmetric fun x => v x) :
    exchangeH N v = 0 := by
  simp only [exchangeH, sum_apply, sub_apply,
    ContinuousLinearMap.id_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply sub_eq_zero.mpr
  exact (PiLp.ext (fun x => hv (pathSwap i) x)).symm

/-- The normalized +x polarized product ket has equal positive amplitudes. -/
def plusX (N : ℕ) : Space N := WithLp.toLp 2
  (fun _ : Config N => ((Real.sqrt (Fintype.card (Config N) : ℝ))⁻¹ : ℝ))

@[simp] theorem plusX_symmetric (N : ℕ) : Symmetric fun x => plusX N x := fun _ _ => rfl

@[simp] theorem plusX_norm (N : ℕ) : ‖plusX N‖ = 1 := by
  have hcard : (0:ℝ) < Fintype.card (Config N) := by exact_mod_cast Fintype.card_pos
  have hs : ‖plusX N‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ _ : Config N, ‖((((Real.sqrt (Fintype.card (Config N):ℝ))⁻¹):ℝ):ℂ)‖^2) = _
    simp [Real.norm_eq_abs, sq_abs, inv_pow]
  nlinarith [norm_nonneg (plusX N)]

/-- The permutation of classical configurations induced by a Pauli X gate. -/
def flip {N : ℕ} (i : Fin N) : Equiv.Perm (Config N) where
  toFun x j := if j=i then !(x j) else x j
  invFun x j := if j=i then !(x j) else x j
  left_inv x := by funext j; by_cases h : j=i <;> simp [h]
  right_inv x := by funext j; by_cases h : j=i <;> simp [h]

def flipUnitary {N : ℕ} (i : Fin N) : Space N ≃ₗᵢ[ℂ] Space N :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (flip i)

def sx {N : ℕ} (i : Fin N) : Op N :=
  (1/2:ℂ) • (flipUnitary i).toLinearIsometry.toContinuousLinearMap

def jx (N : ℕ) : Op N := ∑ i : Fin N, sx i

theorem sx_norm {N : ℕ} (i : Fin N) : ‖sx i‖ = 1/2 := by
  rw [sx, norm_smul, LinearIsometry.norm_toContinuousLinearMap]
  norm_num

theorem jx_norm (N : ℕ) : ‖jx N‖ ≤ (N:ℝ)/2 := by
  calc
    _ ≤ ∑ i : Fin N, ‖sx i‖ := norm_sum_le ..
    _ = _ := by simp_rw [sx_norm]; simp; ring

@[simp] theorem jx_plusX (N : ℕ) : jx N (plusX N) = ((N:ℂ)/2) • plusX N := by
  have he (i : Fin N) : (sx i) (plusX N) = (1/2:ℂ) • plusX N := rfl
  simp only [jx, sum_apply, he, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  ring_nf

/-- Sharp norm bound for each normalized transverse quadrature. On one site
`u Sʸ + v Sᶻ` is `Sᶻ (v I − i u X)` with X the Pauli bit flip, in the
basis whose Boolean `true` labels spin up. -/
def transverseSite {N : ℕ} (i : Fin N) (u v : ℝ) : Op N :=
  (diagonal (fun x => z x i)).comp
    ((v:ℂ) • ContinuousLinearMap.id ℂ (Space N) +
      (-(u:ℂ)*Complex.I) • (flipUnitary i).toLinearIsometry.toContinuousLinearMap)

def transverse (N : ℕ) (u v : ℝ) : Op N := ∑ i : Fin N, transverseSite i u v

theorem flip_im_zero {N : ℕ} (i : Fin N) (ψ : Space N) :
    (⟪ψ, flipUnitary i ψ⟫_ℂ).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [inner_conj_symm]
  have h := (flipUnitary i).inner_map_map ψ (flipUnitary i ψ)
  have hi : flipUnitary i (flipUnitary i ψ) = ψ := by
    apply PiLp.ext
    intro x
    change ψ ((flip i).symm ((flip i).symm x)) = ψ x
    have hflip : (flip i).symm = flip i := rfl
    rw [hflip, ←hflip]
    exact congrArg (fun y : Config N => ψ y) ((flip i).left_inv x)
  rwa [hi] at h

theorem transverseSite_norm {N : ℕ} (i : Fin N) (u v : ℝ) (huv : u^2+v^2=1) :
    ‖transverseSite i u v‖ ≤ 1/2 := by
  let Z := diagonal (fun x : Config N => z x i)
  let R : Op N := (v:ℂ) • ContinuousLinearMap.id ℂ (Space N) +
    (-(u:ℂ)*Complex.I) • (flipUnitary i).toLinearIsometry.toContinuousLinearMap
  have hZ : ‖Z‖ ≤ 1/2 := diagonal_norm _ _ (by norm_num) (fun x => by unfold z; split <;> norm_num)
  have hR : ‖R‖ ≤ 1 := by
    apply R.opNorm_le_bound (by norm_num)
    intro ψ
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(v:ℂ) • ψ + (-(u:ℂ)*Complex.I) • flipUnitary i ψ‖^2 ≤ ‖ψ‖^2
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_left (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ),
      norm_smul, norm_smul, (flipUnitary i).norm_map]
    simp only [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, Complex.conj_ofReal, RCLike.re_to_complex,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, flip_im_zero]
    nlinarith only [congrArg (fun r : ℝ => r * ‖ψ‖^2) huv]
  calc
    _ ≤ ‖Z‖*‖R‖ := Z.opNorm_comp_le R
    _ ≤ (1/2:ℝ)*1 := mul_le_mul hZ hR (norm_nonneg _) (by norm_num)
    _ = _ := mul_one _

theorem transverse_norm (N : ℕ) (u v : ℝ) (huv : u^2+v^2=1) :
    ‖transverse N u v‖ ≤ (N:ℝ)/2 := by
  calc
    _ ≤ ∑ i : Fin N, ‖transverseSite i u v‖ := norm_sum_le ..
    _ ≤ ∑ _i : Fin N, (1/2:ℝ) := Finset.sum_le_sum (fun i _ => transverseSite_norm i u v huv)
    _ = _ := by simp; ring

/-- Total conserved z spin in the computational basis. -/
def jz (N : ℕ) : Op N := diagonal (fun x => ∑ i, z x i)

theorem permute_charge {N : ℕ} (p : Equiv.Perm (Fin N)) (v : Space N) :
    permute p (jz N v) = jz N (permute p v) := by
  apply PiLp.ext
  intro x
  change (∑ i, z (fun j => x (p j)) i) * _ = (∑ i, z x i) * _
  exact congrArg (· * v (fun i => x (p i))) (Equiv.sum_comp p (fun i => z x i))

theorem chain_charge (n : ℕ) (ε : ℝ) (v : Space (n+2)) :
    chainH n ε (jz (n+2) v) = jz (n+2) (chainH n ε v) := by
  have hzz : zz n (jz (n+2) v) = jz (n+2) (zz n v) := by
    apply PiLp.ext
    intro x
    exact mul_left_comm ..
  simp only [chainH, add_apply, smul_apply,
    map_add, map_smul, hzz, exchangeH, sum_apply,
    sub_apply, ContinuousLinearMap.id_apply, map_sum, map_sub,
    swapOp_apply, permute_charge]

theorem flip_twice {N : ℕ} (i : Fin N) (ψ : Space N) : flipUnitary i (flipUnitary i ψ) = ψ := by
  apply PiLp.ext
  intro x
  exact congrArg (fun y : Config N => ψ y) ((flip i).left_inv x)

theorem flip_symmetric {N : ℕ} (i : Fin N) (ψ φ : Space N) :
    ⟪flipUnitary i ψ,φ⟫_ℂ = ⟪ψ,flipUnitary i φ⟫_ℂ := by
  have h := (flipUnitary i).inner_map_map ψ (flipUnitary i φ)
  rwa [flip_twice] at h

theorem jx_symmetric {N : ℕ} (ψ φ : Space N) : ⟪jx N ψ,φ⟫_ℂ = ⟪ψ,jx N φ⟫_ℂ := by
  simp only [jx, sum_apply, inner_sum, sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪(1/2:ℂ) • flipUnitary i ψ,φ⟫_ℂ = ⟪ψ,(1/2:ℂ) • flipUnitary i φ⟫_ℂ
  rw [inner_smul_left (𝕜:=ℂ), inner_smul_right (𝕜:=ℂ), flip_symmetric]
  have hc := Complex.conj_ofReal (1/2:ℝ)
  push_cast at hc
  rw [hc]

private theorem z_flip_anticommute {N : ℕ} (i : Fin N) (ψ : Space N) :
    flipUnitary i (diagonal (fun x => z x i) ψ) = - diagonal (fun x => z x i) (flipUnitary i ψ) := by
  apply PiLp.ext
  intro x
  change z ((flip i).symm x) i * ψ ((flip i).symm x) = -(z x i * ψ ((flip i).symm x))
  have hs : z ((flip i).symm x) i = -z x i := by
    simp [flip, z]; split <;> simp_all <;> ring
  rw [hs, neg_mul]

theorem transverseSite_symmetric {N : ℕ} (i : Fin N) (u v : ℝ) (ψ φ : Space N) :
    ⟪transverseSite i u v ψ,φ⟫_ℂ = ⟪ψ,transverseSite i u v φ⟫_ℂ := by
  let Z := diagonal (fun x : Config N => z x i)
  have hZ (a b : Space N) : ⟪Z a,b⟫_ℂ = ⟪a,Z b⟫_ℂ :=
    diagonal_symmetric _ (fun x => by unfold z; split <;> norm_num) a b
  change ⟪Z ((v:ℂ) • ψ + (-(u:ℂ)*Complex.I) • flipUnitary i ψ),φ⟫_ℂ =
    ⟪ψ,Z ((v:ℂ) • φ + (-(u:ℂ)*Complex.I) • flipUnitary i φ)⟫_ℂ
  rw [hZ, map_add, map_smul, map_smul, inner_add_left, inner_add_right,
    inner_smul_left (𝕜:=ℂ), inner_smul_left (𝕜:=ℂ),
    inner_smul_right (𝕜:=ℂ), inner_smul_right (𝕜:=ℂ), flip_symmetric]
  have hF : flipUnitary i (Z φ) = -Z (flipUnitary i φ) := z_flip_anticommute i φ
  rw [hF, inner_neg_right]
  simp

theorem transverse_symmetric {N : ℕ} (u v : ℝ) (ψ φ : Space N) :
    ⟪transverse N u v ψ,φ⟫_ℂ = ⟪ψ,transverse N u v φ⟫_ℂ := by
  simp only [transverse, sum_apply, sum_inner, inner_sum, transverseSite_symmetric]

end
end Squeezing.ChainOperators
