module

public import Mbl.LateTime.DirectSum
public import Mbl.Memory.Sign
public import Mbl.Memory.AlmostCommuting

/-!
# Finite-time dephasing after a small change of basis

The nearby block Hamiltonian retains each individual eigenvalue
correction. Its evolution stays close to the true evolution at
every time, including times much larger than the inverse errors.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Mbl.LateTime

open Memory Mbl.Localization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V P H K A B : Matrix ι ι ℂ} {T : ℝ}

lemma unitary_coords_error (hv : V ∈ unitary (Matrix ι ι ℂ)) (hp : P ∈ unitary (Matrix ι ι ℂ)) :
    ‖P - coords V P‖ ≤ 2 * ‖V - 1‖ := by
  rw [show P - coords V P = P * (1 - V) + star (1 - V) * P * V by
    rw [coords, star_sub, star_one]; noncomm_ring]
  apply (norm_add_le _ _).trans
  rw [CStarRing.norm_mem_unitary_mul _ hp, CStarRing.norm_mul_mem_unitary _ hv,
    CStarRing.norm_mul_mem_unitary _ hp, norm_star, norm_sub_rev, two_mul]

theorem frontapprox (hv : V ∈ unitary (Matrix ι ι ℂ)) (hK : K.IsHermitian)
    (he : coords V K = H) (t : ℝ) :
    ‖propagator K t - propagator H t‖ ≤ 2 * ‖V - 1‖ := by
  have hh := unitary_coords_error hv (propagator_unitary hK.isSelfAdjoint t)
  rwa [coords_propagator hv, he] at hh

theorem orbit_frame (hv : V ∈ unitary (Matrix ι ι ℂ)) (hK : K.IsHermitian)
    (he : coords V K = H) (A : Matrix ι ι ℂ) (t : ℝ) :
    ‖orbit K A t - orbit H A t‖ ≤ 4 * ‖V - 1‖ * ‖A‖ := by
  have hH : H.IsHermitian := he ▸ coords_hermitian V hK
  refine (conjugation_distance (propagator_unitary hK.isSelfAdjoint t)
    (propagator_unitary hH.isSelfAdjoint t) A).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg A))
  linarith [frontapprox hv hK he t]

lemma unitary_square_change {X Y : Matrix ι ι ℂ}
    (hx : X ∈ unitary (Matrix ι ι ℂ)) (hy : Y ∈ unitary (Matrix ι ι ℂ)) :
    ‖X * X - Y * Y‖ ≤ 2 * ‖X - Y‖ := by
  rw [show X * X - Y * Y = (X - Y) * X + Y * (X - Y) by noncomm_ring]
  apply (norm_add_le _ _).trans
  rw [CStarRing.norm_mul_mem_unitary _ hx, CStarRing.norm_mem_unitary_mul _ hy, two_mul]

theorem otoc_frame (hv : V ∈ unitary (Matrix ι ι ℂ)) (hK : K.IsHermitian)
    (he : coords V K = H)
    (hA : A.IsHermitian) (ha : A * A = 1) (hB : B.IsHermitian) (hb : B * B = 1) (t : ℝ) :
    ‖otoc K A B t - otoc H A B t‖ ≤ 8 * ‖V - 1‖ := by
  have hH : H.IsHermitian := he ▸ coords_hermitian V hK
  have hx {L : Matrix ι ι ℂ} (hL : L.IsHermitian) :
      orbit L A t * B ∈ unitary (Matrix ι ι ℂ) :=
    mul_mem (unitary_of_sign (orbit_hermitian L hA t) (square_orbit hL ha t)) (unitary_of_sign hB hb)
  rw [otoc, otoc, Matrix.mul_assoc, Matrix.mul_assoc (orbit H A t * B)]
  apply (unitary_square_change (hx hK) (hx hH)).trans
  rw [← Matrix.sub_mul, CStarRing.norm_mul_mem_unitary _ (unitary_of_sign hB hb)]
  have hm := (orbit_frame hv hK he A t).trans
    (mul_le_of_le_one_right (by positivity) (sign_contraction hA ha))
  linarith

lemma squareFromProduct_change {X Y : Matrix ι ι ℂ} :
    ‖squareFromProduct X - squareFromProduct Y‖ ≤ 2 * ‖X - Y‖ := by
  rw [show squareFromProduct X - squareFromProduct Y = - (X - Y) - star (X - Y) by
    rw [squareFromProduct, squareFromProduct, star_sub]; abel]
  apply (norm_sub_le _ _).trans
  rw [norm_neg, norm_star, two_mul]

theorem commutator_frame (hv : V ∈ unitary (Matrix ι ι ℂ)) (hK : K.IsHermitian)
    (he : coords V K = H)
    (hA : A.IsHermitian) (ha : A * A = 1) (hB : B.IsHermitian) (hb : B * B = 1) (hT : 0 < T) :
    ‖mean (commutatorSquare K A B) T - mean (commutatorSquare H A B) T‖ ≤
      16 * ‖V - 1‖ := by
  have hH : H.IsHermitian := he ▸ coords_hermitian V hK
  rw [mean_commutatorSquare hK hA ha hB hb hT, mean_commutatorSquare hH hA ha hB hb hT]
  apply squareFromProduct_change.trans
  rw [← mean_sub (otoc_continuous hK A B) (otoc_continuous hH A B)]
  have hh := mean_interval_bound hT (F := fun t => otoc K A B t - otoc H A B t)
    (fun t _ => otoc_frame hv hK he hA ha hB hb t)
  linarith


theorem commutator_basis_change (hp : P ∈ unitary (Matrix ι ι ℂ)) (hK : K.IsHermitian)
    (A B : Matrix ι ι ℂ) (T : ℝ) :
    ‖mean (commutatorSquare K A B) T - (1 + 1)‖ =
      ‖mean (commutatorSquare (coords P K) (coords P A) (coords P B)) T - (1 + 1)‖ := by
  rw [← coords_norm hp, coords_sub, ← mean_coords (commutatorSquare_continuous hK A B)]
  have h1 : coords P (1 + 1) = 1 + 1 := by
    rw [coords, mul_add, add_mul]
    exact congrArg₂ (· + ·) (coords_one hp) (coords_one hp)
  simp only [h1, commutatorSquare, coords_mul hp, coords_star, coords_sub, coords_orbit hp]
  rfl

section DirectSum

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {K V : Matrix (ι × Ω) (ι × Ω) ℂ} {A B U : Ω → Matrix ι ι ℂ}
    {E e : Ω → ι → ℝ} {b : Ω → ℝ} {δ ε η : ℝ}

theorem block_frame (hU : ∀ a, U a ∈ unitary (Matrix ι ι ℂ))
    (hE : coords (V * blockDiagonal U) K = realDiag (fun y => E y.2 y.1)) :
    coords V K = blockDiagonal (fun a => dressed (U a) (E a)) := by
  apply coords_injective (Blocks.block_unitary hU)
  rw [Blocks.block_coords]
  simp_rw [fun a => coords_dressed (hU a) (E a)]
  rw [show coords (blockDiagonal U) (coords V K) = coords (V * blockDiagonal U) K by
    simp only [coords, star_mul, Matrix.mul_assoc], hE]
  exact (Matrix.blockDiagonal_diagonal (fun a i => (E a i : ℂ))).symm

theorem frame_fronttime
    (hv : V ∈ unitary (Matrix (ι × Ω) (ι × Ω) ℂ)) (hV : ‖V - 1‖ ≤ η)
    (hU : ∀ a, U a ∈ unitary (Matrix ι ι ℂ))
    (hE : coords (V * blockDiagonal U) K =
      realDiag (fun y => E y.2 y.1 + b y.2 + e y.2 y.1))
    (he : ∀ a i, |e a i| ≤ ε) (hδ : 4 * ε < δ) (hT : 0 < T)
    (hpair : ∀ a, PairGap (E a) δ)
    (hA : ∀ a, (A a).IsHermitian) (ha : ∀ a, A a * A a = 1)
    (hB : ∀ a, (B a).IsHermitian) (hb : ∀ a, B a * B a = 1)
    (hx : ∀ a i, coords (U a) (A a) i i = 0) (hy : ∀ a i, coords (U a) (B a) i i = 0) :
    ‖mean (commutatorSquare K (blockDiagonal A) (blockDiagonal B)) T - (1 + 1)‖ ≤
      16 * η + 36 / (T * (δ - 4 * ε)) := by
  let G := fun a i => E a i + b a + e a i
  let L := fun a => dressed (U a) (G a)
  have hK := hermitian_of_levels (mul_mem hv (Blocks.block_unitary hU)) hE
  have hl : coords V K = blockDiagonal L := block_frame (E := G) hU hE
  have hm := commutator_frame hv hK hl (Blocks.hermitian hA) (Blocks.square ha)
    (Blocks.hermitian hB) (Blocks.square hb) hT
  have hs := direct_sum_fronttime hU (fun a => coords_dressed (hU a) (G a)) (sub_pos.mpr hδ) hT
    (fun a => (hpair a).corrected (he a) (b a)) hA ha hB hb hx hy
  rw [← sub_add_sub_cancel _ (mean (commutatorSquare (blockDiagonal L)
    (blockDiagonal A) (blockDiagonal B)) T)]
  exact (norm_add_le _ _).trans
    (add_le_add (hm.trans (mul_le_mul_of_nonneg_left hV (by norm_num))) hs)

end DirectSum

end Mbl.LateTime
