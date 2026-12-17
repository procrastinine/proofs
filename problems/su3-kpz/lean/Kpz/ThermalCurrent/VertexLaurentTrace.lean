import Kpz.ThermalCurrent.VertexQuadraticBound

/-!
# A dyadic trace estimate for noncommuting letters

To keep track of products of many small matrices it suffices to
estimate a fixed moment of each matrix separately. We prove the
normalized trace bound by reflecting a maximizing word about its
midpoint and rotating the reflection back to the beginning.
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

private lemma pow_finite (h : A.Finite) (n : ℕ) : (A^n).Finite := by
  induction n with
  | zero => rw [pow_zero]; exact Set.finite_singleton _
  | succ n ih => rw [pow_succ]; exact ih.mul h

private lemma pow_star (h : ∀ X ∈ A, Xᴴ ∈ A) {n : ℕ} (hX : X ∈ A^n) :
    Xᴴ ∈ A^n := by
  induction n generalizing X with
  | zero =>
    rw [pow_zero,Set.mem_one] at *
    rw [hX,conjTranspose_one]
  | succ n ih =>
    rw [pow_succ] at hX
    obtain ⟨Y,hY,Z,hZ,rfl⟩ := Set.mem_mul.mp hX
    rw [pow_succ',conjTranspose_mul]
    exact Set.mul_mem_mul (h Z hZ) (ih hY)

lemma trace_cs (X Y : Mat α) :
    ‖ntr (X * Y)‖^2 ≤ ‖ntr (Xᴴ * X)‖ * ‖ntr (Yᴴ * Y)‖ := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_tauA_mul_le X Y) 2).trans ?_
  rw [mul_pow, normalizedHS_sq, normalizedHS_sq]
  exact mul_le_mul (Complex.re_le_norm _) (Complex.re_le_norm _)
    (by rw [← normalizedHS_sq]; positivity) (norm_nonneg _)

private lemma double_first (h : ∀ X ∈ A, Xᴴ ∈ A) (hm : m ≤ k)
    (hX : X ∈ A^m) (hY : Y ∈ A^(2*k-m))
    (hu : ∀ Z ∈ A^(2*k), ‖ntr Z‖ ≤ a) (he : ‖ntr (X * Y)‖ = a) :
    ∃ Z ∈ A^(2*k-2*m), ‖ntr ((Xᴴ * X) * Z)‖ = a := by
  rw [show 2*k-m = k-m+k by omega, pow_add] at hY
  obtain ⟨B,hB,C,hC,rfl⟩ := Set.mem_mul.mp hY
  have hU : X*B ∈ A^k := by
    have h' : X*B ∈ A^m * A^(k-m) := Set.mul_mem_mul hX hB
    rwa [← pow_add, Nat.add_sub_of_le hm] at h'
  have hle (U : Mat α) (hU : U ∈ A^k) : ‖ntr (Uᴴ*U)‖ ≤ a :=
    hu _ (by rw [two_mul,pow_add]; exact Set.mul_mem_mul (pow_star h hU) hU)
  have hq := trace_cs (X * B) C
  rw [Matrix.mul_assoc,he] at hq
  have hq' : ‖ntr ((X * B)ᴴ * (X * B))‖ = a := by
    by_contra hn
    have hf := lt_of_le_of_ne (hle _ hU) hn
    have ha := lt_of_le_of_lt (norm_nonneg _) hf
    rw [sq] at hq
    exact (not_lt_of_ge hq) ((mul_le_mul_of_nonneg_left (hle C hC)
      (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_right hf ha))
  refine ⟨B*Bᴴ,?_,?_⟩
  · rw [show 2*k-2*m = k-m+(k-m) by omega,pow_add]
    exact Set.mul_mem_mul hB (pow_star h hB)
  rw [conjTranspose_mul,Matrix.mul_assoc,ntr_mul_comm,← Matrix.mul_assoc Xᴴ X,
    Matrix.mul_assoc] at hq'
  exact hq'

/-- A word of length 2^(n+1) has absolute normalized trace no
larger than the largest moment of that order of a single letter. -/
theorem dyadic_trace (hf : A.Finite) (h : ∀ X ∈ A, Xᴴ ∈ A)
    (hb : ∀ X ∈ A, ‖ntr ((Xᴴ * X)^(2^n))‖ ≤ a)
    (hY : Y ∈ A^(2*2^n)) : ‖ntr Y‖ ≤ a := by
  let k := 2^n
  have hk : 0 < k := pow_pos (by decide) n
  obtain ⟨Z,hZ,hmax⟩ := Set.exists_max_image (A^(2*k)) (fun Z => ‖ntr Z‖)
    (pow_finite hf _) ⟨Y,hY⟩
  refine (hmax Y hY).trans ?_
  let b := ‖ntr Z‖
  have h0 : ∃ X ∈ A, ∃ Y ∈ A^(2*k-1), ‖ntr (X * Y)‖ = b := by
    have hu : Z ∈ A * A^(2*k-1) := by
      rw [← pow_succ',show 2*k-1+1 = 2*k by omega]
      exact hZ
    obtain ⟨X,hX,W,hW,h'⟩ := Set.mem_mul.mp hu
    exact ⟨X,hX,W,hW,by rw [h']⟩
  obtain ⟨X,hX,W,hW,h'⟩ := h0
  have hf' (i : ℕ) (hi : i ≤ n) :
      ∃ Y ∈ A^(2*k-2*2^i), ‖ntr (((Xᴴ * X)^(2^i)) * Y)‖ = b := by
    induction i with
    | zero =>
      simpa only [pow_zero,pow_one] using double_first h (show 1 ≤ k by omega)
        (X:=X) (by rw [pow_one]; exact hX) hW hmax h'
    | succ i ih =>
      obtain ⟨W,hW,hw⟩ := ih (by omega)
      have hm : 2*2^i ≤ k := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) hi
      have hh : (Xᴴ * X)^(2^i) ∈ A^(2*2^i) := by
        rw [pow_mul,sq]
        exact Set.pow_mem_pow (Set.mul_mem_mul (h _ hX) hX)
      obtain ⟨B,hB,hb⟩ := double_first h hm hh hW hmax hw
      rw [conjTranspose_pow,conjTranspose_mul,conjTranspose_conjTranspose,
        ← sq,← pow_mul,← pow_succ] at hb
      rw [pow_succ' 2 i]
      refine ⟨B,hB,?_⟩
      rwa [← pow_succ' 2 i]
  obtain ⟨W,hW,hw⟩ := hf' n le_rfl
  change W ∈ A^(2*k-2*k) at hW
  rw [tsub_self,pow_zero,Set.mem_one] at hW
  rw [hW,mul_one] at hw
  exact hw.ge.trans (hb X hX)

end Laurent
end Kpz.ThermalCurrent
