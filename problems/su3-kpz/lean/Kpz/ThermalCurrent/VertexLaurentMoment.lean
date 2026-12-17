import Kpz.ThermalCurrent.VertexLaurentTrace
import Kpz.ThermalCurrent.VertexQuadraticTest

/-!
# Bounds on products of Laurent coefficients

For a power of two we use the absolutely convex hull of its
normalized trace unit ball. Doubling the exponent before multiplying
gives product estimates even when the two lists of factors have
been conjugated by different unitaries.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {A : Set (Mat α)} {X Y : Mat α} {n k m : ℕ} {a b : ℝ}

open scoped Pointwise

def good (n : ℕ) (X : Mat α) : Prop :=
  ‖ntr ((Xᴴ * X)^(2^n))‖ ≤ 1

lemma good.star (h : good n X) : good n Xᴴ := by
  unfold good at *
  rw [conjTranspose_conjTranspose]
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : 2^n ≠ (0:ℕ))
  have he (m : ℕ) : X * (Xᴴ * X)^m = (X * Xᴴ)^m * X := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,pow_succ,← Matrix.mul_assoc,ih]
      simp only [Matrix.mul_assoc]
  rw [hm,pow_succ,← Matrix.mul_assoc,← he,ntr_mul_comm _ Xᴴ,← Matrix.mul_assoc,← pow_succ']
  rwa [hm] at h

lemma good.mul (hx : good (n+1) X) (hy : good (n+1) Y) : good n (X * Y) := by
  let A : Set (Mat α) := {X,Y,Xᴴ,Yᴴ}
  have hf : A.Finite := by simp [A]
  have hs : ∀ Z ∈ A, Zᴴ ∈ A := by
    simp only [A,Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro Z (rfl|rfl|rfl|rfl) <;> simp
  have hb : ∀ Z ∈ A, good (n+1) Z := by
    simp only [A,Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro Z (rfl|rfl|rfl|rfl)
    · exact hx
    · exact hy
    · exact hx.star
    · exact hy.star
  apply dyadic_trace (n:=n+1) hf hs hb
  rw [pow_succ' 2 n, ← Nat.mul_assoc, pow_mul]
  apply Set.pow_mem_pow
  rw [pow_mul,sq,sq,conjTranspose_mul]
  exact Set.mul_mem_mul (Set.mul_mem_mul (by simp [A]) (by simp [A]))
    (Set.mul_mem_mul (by simp [A]) (by simp [A]))

inductive Moment (n : ℕ) : Mat α → ℝ → Prop where
  | atom {X : Mat α} (h : good n X) : Moment n X 1
  | smul {X : Mat α} {a : ℝ} (z : ℂ) (hx : Moment n X a) : Moment n (z • X) (‖z‖*a)
  | add {X Y : Mat α} {a b : ℝ} (hx : Moment n X a) (hy : Moment n Y b) : Moment n (X+Y) (a+b)
  | mono {X : Mat α} {a b : ℝ} (hx : Moment n X a) (hab : a ≤ b) : Moment n X b

lemma Moment.nonneg (hx : Moment n X a) : 0 ≤ a := by
  induction hx with
  | atom => exact zero_le_one
  | smul _ _ ih => exact mul_nonneg (norm_nonneg _) ih
  | add _ _ ih ij => exact add_nonneg ih ij
  | mono _ h ih => exact ih.trans h

lemma Moment.star (hx : Moment n X a) : Moment n Xᴴ a := by
  induction hx with
  | atom h => exact .atom h.star
  | smul z _ ih =>
    rw [conjTranspose_smul]
    simpa only [norm_star] using ih.smul (Star.star z)
  | add _ _ ih ij => rw [conjTranspose_add]; exact .add ih ij
  | mono _ h ih => exact .mono ih h

lemma Moment.mul (hx : Moment (n+1) X a) (hy : Moment (n+1) Y b) :
    Moment n (X * Y) (a*b) := by
  induction hx with
  | atom h =>
    induction hy with
    | atom h' => rw [one_mul]; exact .atom (h.mul h')
    | smul z _ ih => rw [Matrix.mul_smul,mul_left_comm (1:ℝ)]; exact ih.smul _
    | add _ _ ih ij => rw [Matrix.mul_add,mul_add]; exact ih.add ij
    | mono _ h ih => exact ih.mono (mul_le_mul_of_nonneg_left h zero_le_one)
  | smul z _ ih => rw [Matrix.smul_mul,mul_assoc]; exact ih.smul _
  | add _ _ ih ij => rw [Matrix.add_mul,add_mul]; exact ih.add ij
  | mono _ h ih => exact ih.mono (mul_le_mul_of_nonneg_right h hy.nonneg)

lemma Moment.hs (hx : Moment 0 X a) : normalizedHS X ≤ a := by
  induction hx with
  | atom h =>
    have h' := (Complex.re_le_norm _).trans h
    rw [pow_zero,pow_one] at h'
    change (Kpz.Rows.Gate.tauA _).re ≤ _ at h'
    rw [← normalizedHS_sq] at h'
    nlinarith
  | smul z _ ih =>
    rw [normalizedHS,hn_smul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)
  | add _ _ ih ij => exact (normalizedHS_add_le ..).trans (add_le_add ih ij)
  | mono _ h ih => exact ih.trans h


lemma Moment.of_ntr (ha : 0 < a) (hx : ‖ntr ((Xᴴ*X)^(2^n))‖ ≤ a^(2*2^n)) :
    Moment n X a := by
  have hz : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hh : good n ((a:ℂ)⁻¹ • X) := by
    rw [good,conjTranspose_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,smul_pow,ntr_smul,norm_mul,
      norm_pow,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,
      inv_pow,inv_pow,← pow_mul,inv_mul_le_iff₀ (by positivity),mul_one]
    exact hx
  have h' := (Moment.atom hh).smul (a:ℂ)
  rwa [smul_smul,mul_inv_cancel₀ hz,one_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos ha,mul_one] at h'

variable {β : Type} [Fintype β] [DecidableEq β]

lemma Moment.map (f : Mat α →ₐ[ℂ] Mat β) (hs : ∀ V, f Vᴴ = (f V)ᴴ)
    (ht : ∀ V, ntr (f V) = ntr V) (hx : Moment n X a) :
    Moment n (f X) a := by
  induction hx with
  | atom h =>
    refine .atom ?_
    rw [good,← hs,← map_mul,← map_pow,ht]
    exact h
  | smul z _ ih => rw [map_smul]; exact ih.smul _
  | add _ _ ih ij => rw [map_add]; exact ih.add ij
  | mono _ h ih => exact ih.mono h

lemma Moment.of_bound [Nonempty α] (hx : ‖X‖ ≤ a) (ha : 0 < a) :
    Moment n X a := by
  refine of_ntr ha ((Quadratic.Endpoint.trace_bound _).trans ?_)
  rw [pow_mul,sq]
  refine (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
  exact (norm_mul_le ..).trans (mul_le_mul (by rw [Matrix.l2_opNorm_conjTranspose]; exact hx)
    hx (norm_nonneg _) ha.le)

lemma Moment.zero (n : ℕ) : Moment n (0 : Mat α) 0 := by
  have h : good n (0 : Mat α) := by
    simp [good,ntr,zero_pow (show 2^n ≠ (0:ℕ) by positivity)]
  simpa using (Moment.atom h).smul 0

lemma Moment.sum {ι : Type} (s : Finset ι) {F : ι → Mat α} {w : ι → ℝ}
    (h : ∀ i ∈ s, Moment n (F i) (w i)) :
    Moment n (∑ i ∈ s, F i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Moment.zero (α:=α) n)
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

end Laurent
end Kpz.ThermalCurrent
