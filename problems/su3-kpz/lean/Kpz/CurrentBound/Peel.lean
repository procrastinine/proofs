import Kpz.Rows.Finite.Powers

/-!
# Processing the sites of a pairing one at a time (proof of lem:column)

In the register–site model, `𝐔_{<k} = 𝐕_{k-1} ⋯ 𝐕_0` (`Uk k`), and the pairing
`Tr(W 𝐔_{<k}^* X 𝐔_{<k})` is processed one site at a time from the right:

* `peel_one` — at a site `k` where `W` has the identity letter, the gate `𝐕_k` acting on
  `X = 𝐕-site part ⊗ H` can be replaced by the identity-letter projection `τ_site(𝐕^* · 𝐕)`
  ("project each site's output letter onto the letter of `O` as soon as the site is processed");
* `peel_last` — at a site where `W` has only traceless letters, the identity-letter part of the
  output drops out;
* `peel_mid` — the empty sites act by the transfer map `Aflat` on `End(𝐀)`;
* `pairing_eq` — the whole pairing `Tr((1⊗(O⊗1))^* 𝐔^*(1⊗X)𝐔)` on `R+1` + `m+1` sites is
  `d^{m+1} Λ_O(C A^m v)` with `v` built from `X` and `Λ_O` a functional on `End(𝐀 ⊗ ℂ^d)`
  depending only on `O`.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker

namespace Kpz.CurrentBound

open Kpz.Rows.Finite

open Kpz.Lax

variable {d s n r : ℕ} [NeZero d]

/-! ### Gate products indexed by `ℕ` -/

/-- `𝐕_j` for `j : ℕ` (the identity beyond the last site). -/
def Vn (j : ℕ) : MR d s n r := if h : j < r then Vj ⟨j, h⟩ else 1

/-- `𝐔_{<k} = 𝐕_{k-1} ⋯ 𝐕_0`. -/
def Uk : ℕ → MR d s n r
  | 0 => 1
  | k + 1 => Vn (d := d) (s := s) k * Uk k

lemma Uk_succ (k : ℕ) (hk : k < r) :
    Uk (d := d) (s := s) (n := n) (r := r) (k + 1) = Vj ⟨k, hk⟩ * Uk k := by
  rw [Uk, Vn, dif_pos hk]

lemma prod_range_Vn (k : ℕ) :
    (((List.range k).reverse).map (Vn (d := d) (s := s) (n := n) (r := r))).prod = Uk k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.reverse_append, List.map_append, List.prod_append, ih]
    simp [Uk]

lemma Ubig_eq_Uk : Ubig d s n r = Uk (d := d) (s := s) (n := n) r := by
  have hr : (List.finRange r).map Fin.val = List.range r := by
    apply List.ext_getElem <;> simp
  rw [← prod_range_Vn, ← hr, ← List.map_reverse, List.map_map, Ubig]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [Vn, dif_pos j.2]

lemma Vj_mem_unitary (j : Fin r) : Vj (d := d) (s := s) (n := n) j ∈ unitary (MR d s n r) := by
  refine Submonoid.list_prod_mem _ fun x hx => ?_
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
  rw [Unitary.mem_iff, star_eq_conjTranspose]
  exact Rb_unitary k j

lemma Vj_unitary (j : Fin r) :
    (Vj (d := d) (s := s) (n := n) j)ᴴ * Vj j = 1 ∧ Vj (d := d) (s := s) (n := n) j * (Vj j)ᴴ = 1 := by
  have := Unitary.mem_iff.mp (Vj_mem_unitary (d := d) (s := s) (n := n) j)
  rwa [star_eq_conjTranspose] at this

lemma Vj_eq_sEmb (j : Fin r) : Vj (d := d) (s := s) (n := n) j = sEmb j (Vst d s n) :=
  (sEmb_Vst j).symm

lemma conjTranspose_sEmb (j : Fin r) (Z : Mt d s n) : (sEmb j Z)ᴴ = sEmb j Zᴴ :=
  conjTranspose_embA _ _

lemma Ub_comm_Vj {i j : Fin r} (hij : i ≠ j) :
    (Ub (d := d) (s := s) (n := n) i).Comm (Vj (d := d) (s := s) (n := n) j) := by
  rw [Vj_eq_sEmb]; exact sEmb_comm hij _

lemma Ub_comm_Uk (k : ℕ) (hk : k < r) : ∀ k' ≤ k,
    (Ub (d := d) (s := s) (n := n) ⟨k, hk⟩).Comm (Uk (d := d) (s := s) (n := n) (r := r) k') := by
  intro k' hk'
  induction k' with
  | zero => exact fun a b => by simp [Uk]
  | succ k' ih =>
    rw [Uk_succ k' (by omega)]
    exact MU.comm_mul _ (Ub_comm_Vj (fun e => by have := congrArg Fin.val e; simp at this; omega))
      (ih (by omega))

lemma Uk_unitary (k : ℕ) :
    (Uk (d := d) (s := s) (n := n) (r := r) k)ᴴ * Uk k = 1 := by
  induction k with
  | zero => simp [Uk]
  | succ k ih =>
    rw [Uk, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Vn k)]
    unfold Vn
    split_ifs with h
    · rw [(Vj_unitary _).1, Matrix.one_mul, ih]
    · simp [ih]

/-! ### Trace manipulations -/

lemma tr4 {m : Type*} [Fintype m] [DecidableEq m] (W A X B : Matrix m m ℂ) :
    trace (W * A * X * B) = trace (X * (B * W * A)) := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]

lemma comm_sum_E {m : Type*} [Fintype m] [DecidableEq m] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : MU (Matrix m m ℂ) ι) {Z : Matrix m m ℂ} (hZ : V.Comm Z) (c : ι → ι → ℂ) :
    Commute (∑ a, ∑ b, c a b • V.E a b) Z := by
  refine Commute.sum_left _ _ _ fun a _ => Commute.sum_left _ _ _ fun b _ => ?_
  exact Commute.smul_left (hZ a b).symm _

/-- The single-site conjugation `Φ Z = 𝐕^* Z 𝐕` on `End(𝐀 ⊗ ℂ^d)`. -/
def Phi1 (Z : Mt d s n) : Mt d s n := (Vst d s n)ᴴ * Z * Vst d s n

lemma conj_Vj_sEmb (j : Fin r) (Z : Mt d s n) :
    (Vj j)ᴴ * sEmb j Z * Vj j = sEmb j (Phi1 Z) := by
  rw [Vj_eq_sEmb, conjTranspose_sEmb, ← map_mul, ← map_mul]; rfl

/-! ### Peeling -/

/-- One site with identity letter in `W`. -/
lemma peel_one (k : ℕ) (hk : k < r) (W : MR d s n r) (hW : (Ub ⟨k, hk⟩).Comm W) (Z : Mt d s n)
    (H : MR d s n r) (hH1 : (Ub ⟨k, hk⟩).Comm H) (hH2 : Commute H (Vj ⟨k, hk⟩)) :
    trace (W * (Uk (k + 1))ᴴ * (sEmb ⟨k, hk⟩ Z * H) * Uk (k + 1))
      = trace (W * (Uk k)ᴴ * (sEmb ⟨k, hk⟩ ((Us (d := d) (s := s) (n := n)).ptr (Phi1 Z)) * H)
          * Uk k) := by
  set V := Vj (d := d) (s := s) (n := n) ⟨k, hk⟩ with hV
  set U := Uk (d := d) (s := s) (n := n) (r := r) k with hU
  have hVu := Vj_unitary (d := d) (s := s) (n := n) ⟨k, hk⟩
  have e1 : Vᴴ * (sEmb ⟨k, hk⟩ Z * H) * V = sEmb ⟨k, hk⟩ (Phi1 Z) * H := by
    rw [← conj_Vj_sEmb, ← hV]
    calc Vᴴ * (sEmb ⟨k, hk⟩ Z * H) * V = Vᴴ * sEmb ⟨k, hk⟩ Z * (H * V) := by
          simp only [Matrix.mul_assoc]
      _ = Vᴴ * sEmb ⟨k, hk⟩ Z * (V * H) := by rw [hH2.eq]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [Uk_succ k hk, conjTranspose_mul]
  have e2 : W * (Uᴴ * Vᴴ) * (sEmb ⟨k, hk⟩ Z * H) * (V * U)
      = W * Uᴴ * (Vᴴ * (sEmb ⟨k, hk⟩ Z * H) * V) * U := by simp only [Matrix.mul_assoc]
  rw [← hV, ← hU, e2, e1, tr4, tr4]
  have hQ : (Ub ⟨k, hk⟩).Comm (H * (U * W * Uᴴ)) := by
    have hUc := Ub_comm_Uk (d := d) (s := s) (n := n) k hk k le_rfl
    exact MU.comm_mul _ hH1 (MU.comm_mul _ (MU.comm_mul _ hUc hW)
      (comm_conjTranspose_of (Ub_Star _) hUc))
  have e3 : sEmb ⟨k, hk⟩ (Phi1 Z) * H * (U * W * Uᴴ)
      = sEmb ⟨k, hk⟩ (Phi1 Z) * (H * (U * W * Uᴴ)) := Matrix.mul_assoc _ _ _
  have e4 : sEmb ⟨k, hk⟩ ((Us (d := d) (s := s) (n := n)).ptr (Phi1 Z)) * H * (U * W * Uᴴ)
      = sEmb ⟨k, hk⟩ ((Us (d := d) (s := s) (n := n)).ptr (Phi1 Z)) * (H * (U * W * Uᴴ)) :=
    Matrix.mul_assoc _ _ _
  rw [e3, e4, ← (Ub ⟨k, hk⟩).trace_ptr, (Ub ⟨k, hk⟩).ptr_mul_right hQ, sEmb_ptr]

/-- The last site processed before the support of `O`: its letters in `W` are traceless. -/
lemma peel_last (k : ℕ) (hk : k < r) (W : MR d s n r) (hW : (Ub ⟨k, hk⟩).ptr W = 0)
    (Z : Mt d s n) :
    trace (W * (Uk (k + 1))ᴴ * sEmb ⟨k, hk⟩ Z * Uk (k + 1))
      = trace (W * (Uk k)ᴴ * sEmb ⟨k, hk⟩ (Phi1 Z - (Us (d := d) (s := s) (n := n)).ptr (Phi1 Z))
          * Uk k) := by
  set V := Vj (d := d) (s := s) (n := n) ⟨k, hk⟩ with hV
  set U := Uk (d := d) (s := s) (n := n) (r := r) k with hU
  rw [Uk_succ k hk, conjTranspose_mul]
  have e2 : W * (Uᴴ * Vᴴ) * sEmb ⟨k, hk⟩ Z * (V * U)
      = W * Uᴴ * (Vᴴ * sEmb ⟨k, hk⟩ Z * V) * U := by simp only [Matrix.mul_assoc]
  rw [← hV, ← hU, e2, conj_Vj_sEmb, tr4, tr4, map_sub, Matrix.sub_mul, trace_sub]
  have hUc := Ub_comm_Uk (d := d) (s := s) (n := n) k hk k le_rfl
  have hP : (Ub ⟨k, hk⟩).Comm (sEmb ⟨k, hk⟩ ((Us (d := d) (s := s) (n := n)).ptr (Phi1 Z))) := by
    rw [← sEmb_ptr]; exact (Ub _).comm_ptr _
  have h0 : trace (sEmb ⟨k, hk⟩ ((Us (d := d) (s := s) (n := n)).ptr (Phi1 Z)) * (U * W * Uᴴ)) = 0 := by
    rw [← (Ub ⟨k, hk⟩).trace_ptr, (Ub ⟨k, hk⟩).ptr_mul_left hP,
      (Ub ⟨k, hk⟩).ptr_mul_right (comm_conjTranspose_of (Ub_Star _) hUc),
      (Ub ⟨k, hk⟩).ptr_mul_left hUc, hW]
    simp
  rw [h0, sub_zero]

/-- The transfer map of an empty site on `End(𝐀)`: `M ↦ τ_site(𝐕^*(M ⊗ 1)𝐕)`. -/
def Aflat (M : Matrix (Reg d s n) (Reg d s n) ℂ) : Matrix (Reg d s n) (Reg d s n) ℂ :=
  ptrS (Phi1 (auxHom (Reg d s n) (Fin d) M))

/-- Empty sites `j, …, j+i-1`. -/
lemma peel_mid (j : ℕ) (W : MR d s n r) (M : Matrix (Reg d s n) (Reg d s n) ℂ) :
    ∀ i : ℕ, j + i ≤ r → (∀ l (hl : l < r), j ≤ l → l < j + i → (Ub ⟨l, hl⟩).Comm W) →
      trace (W * (Uk (j + i))ᴴ * auxHom (Reg d s n) (Cfg d r) M * Uk (j + i))
        = trace (W * (Uk j)ᴴ * auxHom (Reg d s n) (Cfg d r) (Aflat^[i] M) * Uk j) := by
  intro i
  induction i generalizing M with
  | zero => intro _ _; rfl
  | succ i ih =>
    intro hji hW
    have hk : j + i < r := by omega
    have h1 := peel_one (j + i) hk W (hW _ hk (by omega) (by omega))
      (auxHom (Reg d s n) (Fin d) M) 1 (fun a b => by simp) (Commute.one_left _)
    rw [sEmb_aux, Matrix.mul_one, Matrix.mul_one, Us_ptr, sEmb_aux] at h1
    rw [show j + (i + 1) = j + i + 1 by omega, h1, Function.iterate_succ_apply]
    exact ih (Aflat M) (by omega) (fun l hl h1 h2 => hW l hl h1 (by omega))

end Kpz.CurrentBound
