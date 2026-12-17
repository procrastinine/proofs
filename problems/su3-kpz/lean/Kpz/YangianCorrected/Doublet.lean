import Kpz.YangianCorrected.Gevrey
import Kpz.ThermalVertex.Coefficients
import Kpz.ThermalState.Dual
import Kpz.ThermalCurrent.VertexNorm

/-!
# Bounds from the two-dimensional auxiliary representation

The Yangian intertwining equation recursively determines the traceless
part of each coefficient. To bound the remaining part we use the
determinant identity obtained by evaluating a pair of shifted doublets
on the singlet. Both identities are needed only at the level of formal
coefficients.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.Yangian.Corrected
namespace Doublet

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


def tracePart (M : PairM α (Fin 2)) :=
  (2 : ℂ)⁻¹ • (entry 0 0 M + entry 1 1 M)

def singlet (M U : PairM α (Fin 2)) :=
  (2 : ℂ)⁻¹ • (entry 0 0 M * entry 1 1 U - entry 0 1 M * entry 1 0 U -
    entry 1 0 M * entry 0 1 U + entry 1 1 M * entry 0 0 U)

omit [Nonempty α] [Fintype α] in
theorem entry_one (i j : Fin 2) :
    entry i j (1 : PairM α (Fin 2)) = if i = j then 1 else 0 := by
  ext a b
  by_cases hij : i = j <;> simp [entry_apply,Matrix.one_apply,hij]

omit [Nonempty α] in
theorem singlet_left (M : PairM α (Fin 2)) : singlet 1 M = tracePart M := by
  simp [singlet,entry_one,tracePart,add_comm]

omit [Nonempty α] in
theorem singlet_right (M : PairM α (Fin 2)) : singlet M 1 = tracePart M := by
  simp [singlet,entry_one,tracePart]

theorem norm_singlet (M U : PairM α (Fin 2)) : ‖singlet M U‖ ≤ 2 * ‖M‖ * ‖U‖ := by
  have hh (i j k l : Fin 2) : ‖entry i j M * entry k l U‖ ≤ ‖M‖ * ‖U‖ :=
    (norm_mul_le _ _).trans (mul_le_mul (norm_entry i j M) (norm_entry k l U)
      (norm_nonneg _) (norm_nonneg _))
  rw [singlet,norm_smul,norm_inv,Complex.norm_ofNat]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((norm_add_le ..).trans (add_le_add ((norm_sub_le ..).trans (add_le_add
      ((norm_sub_le ..).trans (add_le_add (hh ..) (hh ..))) (hh ..))) (hh ..))) (by norm_num)) ?_
  exact le_of_eq (by ring)

omit [Nonempty α] in
theorem trace_formula (M : PairM α (Fin 2)) :
    (2:ℂ) • (M - auxHom α (Fin 2) (tracePart M)) =
      ∑ i, ∑ j, siteHom α (Fin 2) (eu i j) *
        (siteHom α (Fin 2) (eu j i) * M - M * siteHom α (Fin 2) (eu j i)) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,tracePart,
      entry_apply,siteHom_apply,auxHom_apply,eu_apply,Matrix.one_apply,ite_and] <;> ring

omit [Nonempty α] in
theorem norm_traceless (M : PairM α (Fin 2)) {C : ℝ}
    (h : ∀ i j, ‖siteHom α (Fin 2) (eu i j) * M - M * siteHom α (Fin 2) (eu i j)‖ ≤ C) :
    ‖M‖ ≤ 2 * C + ‖tracePart M‖ := by
  let E := siteHom α (Fin 2)
  have he (i j : Fin 2) : ‖E (eu i j)‖ ≤ 1 := (norm_siteHom _ _).trans (norm_eu_le i j)
  have hb : ‖(2:ℂ) • (M - auxHom α (Fin 2) (tracePart M))‖ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, C := by
    rw [trace_formula]
    refine (norm_sum_le ..).trans (sum_le_sum fun i _ =>
      (norm_sum_le ..).trans (sum_le_sum fun j _ => ?_))
    exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (he i j)).trans
      (h j i))
  simp only [norm_smul,Complex.norm_ofNat,Fin.sum_univ_two] at hb
  exact (norm_le_norm_sub_add M _).trans (add_le_add (by linarith) (norm_register _))

/-- The two factors on the right are the unshifted level-one actions
in the opposite coproduct orders. Scalar parts of `eu i j` commute and
therefore do not affect the equation. -/
def Intertwines (M : ℕ → PairM α (Fin 2)) (A B : Fin 2 → Fin 2 → PairM α (Fin 2)) :=
  ∀ (n : ℕ), 0 < n → ∀ i j,
    siteHom α (Fin 2) (eu i j) * M n - M n * siteHom α (Fin 2) (eu i j) =
      M (n-1) * A i j - B i j * M (n-1)

omit [Nonempty α] in
theorem Intertwines.bound {M : ℕ → PairM α (Fin 2)}
    {A B : Fin 2 → Fin 2 → PairM α (Fin 2)} (h : Intertwines M A B)
    {n : ℕ} (hn : 0 < n) {K : ℝ}
    (hK : ∀ i j, ‖A i j‖ + ‖B i j‖ ≤ K) :
    ‖M n‖ ≤ 2 * (K * ‖M (n-1)‖) + ‖tracePart (M n)‖ := by
  apply norm_traceless
  intro i j
  rw [h n hn]
  refine (norm_sub_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans ?_)
  rw [mul_comm ‖M (n-1)‖,← add_mul]
  exact mul_le_mul_of_nonneg_right (hK _ _) (norm_nonneg _)

def term (z : ℂ) (M : ℕ → PairM α (Fin 2)) (n r k : ℕ) :=
  ((kernel n r k : ℂ) * z^(n-r-k)) • singlet (M r) (M k)

/-- At degree `n ≥ 1` the contribution from the unshifted coefficient
of degree `n` is written separately. The other contributions are the
coefficients of `x^r (x/(1-zx))^k`. -/
def Determinant (z : ℂ) (M : ℕ → PairM α (Fin 2)) :=
  ∀ (n : ℕ), 0 < n → singlet (M n) (M 0) +
    ∑ r ∈ range n, ∑ k ∈ range (n+1), term z M n r k = 0

omit [Nonempty α] in
theorem Determinant.recursion {z : ℂ} {M : ℕ → PairM α (Fin 2)}
    (h : Determinant z M) (h₀ : M 0 = 1) {n : ℕ} (hn : 0 < n) :
    (2:ℂ) • tracePart (M n) = -(∑ r ∈ range n, ∑ k ∈ range n, term z M n r k) := by
  have he : ∑ r ∈ range n, term z M n r n = tracePart (M n) := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hn)]
    · simp [term,kernel,Nat.succ_le_of_lt hn,h₀,singlet_left]
    · intro r _ hr
      simp [term,kernel,hr]
  have hu := h n hn
  simp_rw [sum_range_succ] at hu
  rw [h₀,singlet_right,sum_add_distrib,he] at hu
  rw [two_smul]
  exact eq_neg_of_add_eq_zero_left (by rw [← hu]; abel)

theorem Determinant.trace_bound {z : ℂ} (hz : ‖z‖ ≤ 1) {M : ℕ → PairM α (Fin 2)}
    (h : Determinant z M) (h₀ : M 0 = 1) {n : ℕ} (hn : 0 < n) :
    ‖tracePart (M n)‖ ≤
      ∑ r ∈ range n, ∑ k ∈ range n, kernel n r k * ‖M r‖ * ‖M k‖ := by
  apply le_of_mul_le_mul_left _ (two_pos : (0 : ℝ) < 2)
  calc
    _ = ‖(2:ℂ) • tracePart (M n)‖ := by rw [norm_smul,Complex.norm_ofNat]
    _ ≤ _ := by
      rw [h.recursion h₀ hn, norm_neg, Finset.mul_sum]
      refine (norm_sum_le ..).trans (sum_le_sum fun r _ => ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le ..).trans (sum_le_sum fun k _ => ?_)
      rw [term,norm_smul,norm_mul,Complex.norm_natCast,norm_pow]
      refine (mul_le_mul (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (norm_nonneg _) hz)) (norm_singlet ..) (norm_nonneg _)
        (by positivity)).trans_eq ?_
      ring

theorem coefficient_bound {z : ℂ} (hz : ‖z‖ ≤ 1) {M : ℕ → PairM α (Fin 2)}
    {A B : Fin 2 → Fin 2 → PairM α (Fin 2)} (h₀ : M 0 = 1)
    (hi : Intertwines M A B) (hd : Determinant z M)
    {K R D : ℝ} (hR : 1 ≤ R) (hD : 1 ≤ D) (hK : 4 * K ≤ D)
    (ha : ∀ i j, ‖A i j - B i j‖ ≤ K)
    (hb : ∀ i j, ‖A i j‖ + ‖B i j‖ ≤ K * R) :
    ∀ n, ‖M n‖ ≤ majorant D R n := by
  apply growth hD hR (C := 2 * K) (by linarith) (fun _ => norm_nonneg _)
  · rw [h₀, norm_one]
  intro n hn
  refine le_trans ?_ (add_le_add (le_refl _) (hd.trace_bound hz h₀ hn))
  by_cases hn₁ : n = 1
  · subst n
    rw [show cost R 1 = 1 by simp [cost],mul_one,show 1-1=0 by rfl,h₀,norm_one,mul_one]
    apply norm_traceless
    intro i j
    rw [hi 1 (by decide),show 1-1=0 by rfl,h₀,Matrix.one_mul,Matrix.mul_one]
    exact ha i j
  · simp only [cost, hn₁, ↓reduceIte, mul_assoc]
    exact (hi.bound hn hb).trans_eq (by rw [mul_assoc])

end Doublet
end Kpz.Yangian.Corrected
