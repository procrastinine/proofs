module

public import Mbl.Jacobi.RowLabels
public import Mbl.Jacobi.Variations
public import Mbl.Jacobi.FullGreen
public import Mbl.Jacobi.Response

/-!
# Resolvent rows for Jacobi matrices

The spectral expansion gives an exact algebra-valued inverse. A
matrix unit varies one oriented entry, and the two orientations of a
hopping contribute equally to the mixed response.
-/

@[expose] public section
noncomputable section

open Matrix Finset

namespace Mbl.Jacobi

variable {n : ℕ} {A : Chain n} {d : Fin n → ℝ}
    {R : Type*} [CommRing R] [Algebra ℝ R]

local notation "ι" => algebraMap ℝ R

namespace Row

variable {I : Type*} [Fintype I] [DecidableEq I] {z : R} {H V W : Matrix I I ℝ}
    {G F J : I → Row I R}

def oriented (G : I → Row I R) (i j u : I) : Row I R := G u (point i) • G j

omit [DecidableEq I] in
lemma Variation.add (h : Variation z H V G F) (h' : Variation z H W G J) :
    Variation z H (V + W) G (F + J) := by
  refine ⟨h.base, fun i v => ?_⟩
  rw [add_mulVec, map_add, Pi.add_apply, LinearMap.add_apply, LinearMap.add_apply,
    ← h.change, ← h'.change]
  ring

omit [Fintype I] in
lemma vary_add (G F J : I → Row I R) (x y : I) (k : ℕ) (v : I → ℝ) :
    varyRow G (F+J) x y (k+1) v =
      varyRow G F x y (k+1) v + varyRow G J x y (k+1) v := by
  rw [vary_succ, vary_succ, vary_succ]
  simp only [Pi.add_apply, LinearMap.add_apply]
  ring

end Row

namespace Modes

open Row

variable (S : Modes A) (P : Poles S.e d R)

def rows (i : Fin n) : Row (Fin n) R where
  toFun v := P.transform (fun a => S.column a i * (S.column a ⬝ᵥ v))
  map_add' v w := by
    simp only [Poles.transform, dotProduct_add, mul_add, map_add, add_mul, sum_add_distrib]
  map_smul' t v := by
    have ht (w : R) : t • w = ι t * w := Algebra.smul_def t w
    simp only [Poles.transform, dotProduct_smul, smul_eq_mul, RingHom.id_apply, map_mul,
      ht, mul_sum]
    exact sum_congr rfl fun a _ => by ring

lemma rows_point (i j : Fin n) :
    S.rows P i (point j) = (S.full P).g (site i) (site j) := by
  change P.transform (fun a => S.column a i * (S.column a ⬝ᵥ point j)) = _
  simp only [point, dotProduct_single, mul_one]
  rfl

lemma rows_base (i : Fin n) (v : Fin n → ℝ) :
    P.z * S.rows P i v - S.rows P i (A.matrix *ᵥ v) = ι (v i) := by
  have hc (i j : Fin n) : ∑ a, S.column a i * S.column a j = if i = j then 1 else 0 := by
    simpa only [column, site_injective.eq_iff] using
      S.complete (site i) (site j) (site_mem i).1 (site_mem i).2
  have ht : v i = ∑ a, S.column a i * (S.column a ⬝ᵥ v) := by
    have hh := congrFun (Frame.reconstruct hc v) i
    rw [Finset.sum_apply] at hh
    simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using hh.symm
  have he (a : Fin n) : S.column a ⬝ᵥ A.matrix *ᵥ v = S.e a * (S.column a ⬝ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, A.hermitian.isSymm.eq, S.column_eigen,
      smul_dotProduct, smul_eq_mul]
  change P.z * P.transform _ - P.transform _ = _
  simp only [Poles.transform, he, mul_sum, ← sum_sub_distrib]
  rw [ht, map_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [map_mul]
  linear_combination (ι (S.column a i) * ι (S.column a ⬝ᵥ v)) * P.inv a

lemma variation (i j : Fin n) :
    Variation P.z A.matrix (Matrix.single i j 1) (S.rows P) (oriented (S.rows P) i j) := by
  refine ⟨S.rows_base P, fun u v => ?_⟩
  have hv : Matrix.single i j 1 *ᵥ v = v j • point i := by
    rw [single_mulVec]
    funext l
    by_cases h : l = i <;> simp [point, h]
  rw [hv, map_smul]
  change P.z * (S.rows P u (point i) * S.rows P j v) -
    S.rows P u (point i) * S.rows P j (A.matrix *ᵥ v) = _
  rw [Algebra.smul_def]
  linear_combination S.rows P u (point i) * S.rows_base P j v

lemma row_repeat (x y : Fin n) (k : ℕ) :
    P.L (repeatRow (S.rows P) x y (k+1) (point y)) =
      (Nat.factorial (k+1) : ℝ) * P.L ((S.full P).factor (site x) (site y) k) := by
  rw [repeat_succ, P.scalar, S.rows_point, S.rows_point, S.rows_point, Green.factor,
    (S.full P).symm (site y) (site x)]
  congr 2
  ring

lemma row_varied (x y i j : Fin n) (k : ℕ) :
    P.L (varyRow (S.rows P) (oriented (S.rows P) i j) x y (k+1) (point y)) =
      (Nat.factorial (k+1) : ℝ) *
        (S.full P).response P.L (site x) (site y) k (site i) (site j) := by
  rw [vary_succ, P.scalar, Green.response, Green.middle, Green.middle, Green.middle,
    ← map_add, ← map_add]
  simp only [oriented, LinearMap.smul_apply, smul_eq_mul, S.rows_point, powerSlope,
    Green.link, Green.correction, Green.factor]
  rw [(S.full P).symm (site y) (site i), (S.full P).symm (site y) (site x),
    (S.full P).symm (site x) (site i)]
  congr 2
  ring

lemma row_bond (x y i j : Fin n) (k : ℕ) :
    P.L (varyRow (S.rows P) (oriented (S.rows P) i j + oriented (S.rows P) j i)
      x y (k+1) (point y)) =
      (Nat.factorial (k+1) : ℝ) * 2 *
        (S.full P).response P.L (site x) (site y) k (site i) (site j) := by
  rw [vary_add, map_add, S.row_varied, S.row_varied,
    (S.full P).response_symm P.L _ _ _ (site j) (site i)]
  ring

end Modes

end Mbl.Jacobi
