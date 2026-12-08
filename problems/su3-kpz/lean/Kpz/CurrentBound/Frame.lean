import Kpz.CurrentBound.Schur

/-!
# The frame of the block estimate: factorization of the blocks `P_T 𝒯 P_S`

Abstract setting for prop:block. `A = M_ι(ℂ)` (Hilbert–Schmidt norm `hn`) carries

* `r` sites `U j : MU A (Fin d)`, pairwise commuting,
* matrix units `V : MU A n` of the auxiliary space; `V.ptr` is the normalized auxiliary trace
  `τ_A ⊗ id`,
* the gates `R j` (unitary, `R_j^* = -R_j`, acting trivially on the other sites),
* a degree filtration `deg D` (the operators whose auxiliary factor lies in `𝒟_D`) with the
  degree and norm bounds of lem:create: conjugation by a gate raises the degree by at most two
  (`Phi_deg`), the partial trace over a site preserves it, creation (`create`, constant `ka D`)
  and the identity-to-identity block (`idb`, constant `cdeg D`).

For the permutation chain the frame is `Fc` (`Kpz/CurrentBound/Concrete.lean`, from lem:create
for `Sym^s ℂ^d`); for a two-eigenvalue Lax family it is built from (R1) and (R5).

Operations: `Φ_j Y = R_j^* Y R_j`; `π^S_j` = projection of the letter at `j` onto `ℂ1` (`j ∉ S`,
the partial trace `ptr_j`) or onto the traceless letters (`j ∈ S`, `1 - ptr_j`);
`PSl S l = Π_{j ∈ l} π^S_j`; `conjL l` = conjugation by the gates of `l` processed in list order;
the channel `chan G = τ_A ∘ conjL` over the gates at the sites of `G`, processed from the right
end of the interval (`lI r = [r-1, …, 0]`), i.e. `chan G Y = τ_A(U_G^* Y U_G)` with
`U_G = Π_{j ∈ G} R_j` (larger `j` to the left, eq:finite-channel).

* `erase`: lem:create(b), from (a) at degree `D + 2` and `R^* = -R`; `kap D = ka (D + 2)` bounds
  creation and erasure;
* `fact` / `PS_chan_PS`: `P_T 𝒯_G P_S = τ_A ∘ Π_j (π^T_j Φ_j^{[j ∈ G]} π^S_j)` (Step 1 of the
  proof of prop:block);
* `block_bound`: `‖P_T 𝒯 P_S Y‖ ≤ κ(K)^{|S △ T|} ‖Y‖` for inputs of auxiliary degree `0` and
  `K ≥ 2|S ∪ T|` (Step 1 of the proof of prop:block);
* `diag_replace`: Step 2 of the proof of prop:block: `‖P_S 𝒯 z - P_S 𝒯_S z‖ ≤ r c(K) ‖z‖` for
  `z ∈ Ran P_S` of degree `0`, `K ≥ 2|S|`, with `c = cdeg`.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset

namespace Kpz.CurrentBound

open Kpz.Lax

/-- Data of the block estimate (see the module docstring). -/
structure Frame (ι : Type*) [Fintype ι] [DecidableEq ι] (d r : ℕ) (n : Type*) [Fintype n]
    [DecidableEq n] where
  U : Fin r → MU (Matrix ι ι ℂ) (Fin d)
  V : MU (Matrix ι ι ℂ) n
  /-- The gate `R_j = R(0)` at site `j`. -/
  R : Fin r → Matrix ι ι ℂ
  hU : ∀ j, (U j).Star
  hUU : ∀ i j, i ≠ j → (U i).Commutes (U j)
  hV : V.Star
  hVU : ∀ j, V.Commutes (U j)
  R_unitary : ∀ k, (R k)ᴴ * R k = 1 ∧ R k * (R k)ᴴ = 1
  R_star : ∀ k, (R k)ᴴ = -R k
  comm_R : ∀ {j k : Fin r}, j ≠ k → (U j).Comm (R k)
  /-- The operators whose auxiliary factor has degree at most `D`. -/
  deg : ℕ → Submodule ℂ (Matrix ι ι ℂ)
  deg_mono : Monotone deg
  deg_zero : ∀ z, V.Comm z → z ∈ deg 0
  ptr_deg : ∀ j D, ∀ Y ∈ deg D, (U j).ptr Y ∈ deg D
  Phi_deg : ∀ j D, ∀ Y ∈ deg D, (R j)ᴴ * Y * R j ∈ deg (D + 2)
  /-- The identity-to-identity block preserves degrees. -/
  idb_deg : ∀ j D, ∀ Y ∈ deg D, (U j).Comm Y → (U j).ptr ((R j)ᴴ * Y * R j) ∈ deg D
  /-- The creation constant of lem:create(a) at degree `D`. -/
  ka : ℕ → ℝ
  ka_nonneg : ∀ D, 0 ≤ ka D
  ka_mono : Monotone ka
  /-- lem:create(a). -/
  create : ∀ j D, ∀ Y ∈ deg D, (U j).Comm Y →
    hn ((R j)ᴴ * Y * R j - (U j).ptr ((R j)ᴴ * Y * R j)) ≤ ka D * hn Y
  /-- The constant of lem:create(c) at degree `D`. -/
  cdeg : ℕ → ℝ
  cdeg_nonneg : ∀ D, 0 ≤ cdeg D
  cdeg_mono : Monotone cdeg
  /-- lem:create(c): `‖(𝒱₀ - 1)Y‖ ≤ c(D) ‖Y‖` on `𝒟_D`. -/
  idb : ∀ j D, ∀ Y ∈ deg D, (U j).Comm Y →
    hn ((U j).ptr ((R j)ᴴ * Y * R j) - Y) ≤ cdeg D * hn Y

/-- The number of entries of `l` lying in `X`. -/
def cnt {r : ℕ} (X : Finset (Fin r)) (l : List (Fin r)) : ℕ := (l.filter (· ∈ X)).length

@[simp] lemma cnt_nil {r : ℕ} (X : Finset (Fin r)) : cnt X [] = 0 := rfl

lemma cnt_cons {r : ℕ} (X : Finset (Fin r)) (j : Fin r) (l : List (Fin r)) :
    cnt X (j :: l) = cnt X l + if j ∈ X then 1 else 0 := by
  unfold cnt
  rw [List.filter_cons]
  split_ifs with h1 h2 h2 <;> simp_all

lemma cnt_le_length {r : ℕ} (X : Finset (Fin r)) (l : List (Fin r)) : cnt X l ≤ l.length :=
  List.length_filter_le _ _

/-- The interval `[0, r-1]`, processed from the right end: `[r-1, …, 0]`. -/
def lI (r : ℕ) : List (Fin r) := (List.finRange r).reverse

lemma lI_nodup (r : ℕ) : (lI r).Nodup := by
  unfold lI; rw [List.nodup_reverse]; exact List.nodup_finRange r

lemma mem_lI {r : ℕ} (j : Fin r) : j ∈ lI r := by
  unfold lI; rw [List.mem_reverse]; exact List.mem_finRange j

lemma length_lI (r : ℕ) : (lI r).length = r := by unfold lI; simp

lemma cnt_lI {r : ℕ} (X : Finset (Fin r)) : cnt X (lI r) = X.card := by
  unfold cnt
  rw [← List.toFinset_card_of_nodup ((lI_nodup r).filter _)]
  congr 1
  ext j
  simp [mem_lI]

namespace Frame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d r : ℕ} {n : Type*} [Fintype n]
  [DecidableEq n]
variable (F : Frame ι d r n)

/-! ### Gates and projections -/

/-- `Φ_j Y = R_j^* Y R_j`. -/
def Phi (j : Fin r) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun Y := (F.R j)ᴴ * Y * F.R j
  map_add' Y Y' := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c Y := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

lemma Phi_apply (j : Fin r) (Y : Matrix ι ι ℂ) : F.Phi j Y = (F.R j)ᴴ * Y * F.R j := rfl

/-- `π^S_j`: projection of the letter at `j` onto `ℂ1` (`j ∉ S`) or onto `𝒫'` (`j ∈ S`). -/
def pi (S : Finset (Fin r)) (j : Fin r) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  if j ∈ S then LinearMap.id - (F.U j).ptrL else (F.U j).ptrL

lemma pi_apply (S : Finset (Fin r)) (j : Fin r) (Y : Matrix ι ι ℂ) :
    F.pi S j Y = if j ∈ S then Y - (F.U j).ptr Y else (F.U j).ptr Y := by
  unfold pi; split_ifs <;> rfl

/-- The gate at `j` if `j ∈ G`, the identity otherwise. -/
def gate (G : Finset (Fin r)) (j : Fin r) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  if j ∈ G then F.Phi j else LinearMap.id

lemma gate_apply (G : Finset (Fin r)) (j : Fin r) (Y : Matrix ι ι ℂ) :
    F.gate G j Y = if j ∈ G then F.Phi j Y else Y := by
  unfold gate; split_ifs <;> rfl

/-- `Π_{j ∈ l} π^S_j`. -/
def PSl (S : Finset (Fin r)) (l : List (Fin r)) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  l.foldr (fun j acc => F.pi S j ∘ₗ acc) LinearMap.id

@[simp] lemma PSl_nil (S : Finset (Fin r)) (Y : Matrix ι ι ℂ) : F.PSl S [] Y = Y := rfl

lemma PSl_cons (S : Finset (Fin r)) (j : Fin r) (l : List (Fin r)) (Y : Matrix ι ι ℂ) :
    F.PSl S (j :: l) Y = F.pi S j (F.PSl S l Y) := rfl

/-- Conjugation by the gates of `l`, the head of `l` being processed first. -/
def conjL (l : List (Fin r)) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  l.foldr (fun j acc => acc ∘ₗ F.Phi j) LinearMap.id

@[simp] lemma conjL_nil (Y : Matrix ι ι ℂ) : F.conjL [] Y = Y := rfl

lemma conjL_cons (j : Fin r) (l : List (Fin r)) (Y : Matrix ι ι ℂ) :
    F.conjL (j :: l) Y = F.conjL l (F.Phi j Y) := rfl

/-- One step of the factorized block: `π^T_j ∘ (Φ_j or 1) ∘ π^S_j`. -/
def step (G T S : Finset (Fin r)) (j : Fin r) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  F.pi T j ∘ₗ F.gate G j ∘ₗ F.pi S j

lemma step_apply (G T S : Finset (Fin r)) (j : Fin r) (Y : Matrix ι ι ℂ) :
    F.step G T S j Y = F.pi T j (F.gate G j (F.pi S j Y)) := rfl

/-- The factorized block `Π_{j ∈ l} (π^T_j Φ_j^{[j ∈ G]} π^S_j)`, head first. -/
def conjPat (G T S : Finset (Fin r)) (l : List (Fin r)) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  l.foldr (fun j acc => acc ∘ₗ F.step G T S j) LinearMap.id

@[simp] lemma conjPat_nil (G T S : Finset (Fin r)) (Y : Matrix ι ι ℂ) :
    F.conjPat G T S [] Y = Y := rfl

lemma conjPat_cons (G T S : Finset (Fin r)) (j : Fin r) (l : List (Fin r)) (Y : Matrix ι ι ℂ) :
    F.conjPat G T S (j :: l) Y = F.conjPat G T S l (F.step G T S j Y) := rfl

/-- The projection `P_S` onto words with occupied set exactly `S`. -/
def PS (S : Finset (Fin r)) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ := F.PSl S (lI r)

/-- The channel of the gates at the sites of `G`: `𝒯_G Y = τ_A(U_G^* Y U_G)`. -/
def chan (G : Finset (Fin r)) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  F.V.ptrL ∘ₗ F.conjL ((lI r).filter (· ∈ G))

lemma chan_apply (G : Finset (Fin r)) (Y : Matrix ι ι ℂ) :
    F.chan G Y = F.V.ptr (F.conjL ((lI r).filter (· ∈ G)) Y) := rfl

/-! ### Commutation -/

lemma comm_Rs {j k : Fin r} (hjk : j ≠ k) : (F.U j).Comm (F.R k)ᴴ := by
  rw [F.R_star]; exact (F.U j).comm_neg (F.comm_R hjk)

lemma ptr_Phi {j k : Fin r} (hjk : j ≠ k) (Y : Matrix ι ι ℂ) :
    (F.U j).ptr (F.Phi k Y) = F.Phi k ((F.U j).ptr Y) := by
  rw [Phi_apply, Phi_apply, (F.U j).ptr_mul_right (F.comm_R hjk),
    (F.U j).ptr_mul_left (F.comm_Rs hjk)]

lemma pi_Phi {j k : Fin r} (hjk : j ≠ k) (S : Finset (Fin r)) (Y : Matrix ι ι ℂ) :
    F.pi S j (F.Phi k Y) = F.Phi k (F.pi S j Y) := by
  rw [pi_apply, pi_apply]
  split_ifs
  · rw [map_sub, F.ptr_Phi hjk]
  · exact F.ptr_Phi hjk Y

lemma ptr_ptr_comm (j k : Fin r) (Y : Matrix ι ι ℂ) :
    (F.U j).ptr ((F.U k).ptr Y) = (F.U k).ptr ((F.U j).ptr Y) := by
  by_cases h : j = k
  · subst h; rfl
  · exact (F.U j).ptr_comm_ptr (F.U k) (F.hUU j k h) Y

lemma pi_pi (A B : Finset (Fin r)) (j k : Fin r) (Y : Matrix ι ι ℂ) :
    F.pi A j (F.pi B k Y) = F.pi B k (F.pi A j Y) := by
  simp only [pi_apply]
  split_ifs <;> simp only [MU.ptr_sub, F.ptr_ptr_comm j k] <;> abel

lemma Vptr_pi (S : Finset (Fin r)) (j : Fin r) (Y : Matrix ι ι ℂ) :
    F.V.ptr (F.pi S j Y) = F.pi S j (F.V.ptr Y) := by
  rw [pi_apply, pi_apply]
  split_ifs
  · rw [MU.ptr_sub, F.V.ptr_comm_ptr (F.U j) (F.hVU j)]
  · exact F.V.ptr_comm_ptr (F.U j) (F.hVU j) Y

lemma pi_PSl (A : Finset (Fin r)) (k : Fin r) (S : Finset (Fin r)) :
    ∀ (l : List (Fin r)) (Y : Matrix ι ι ℂ), F.pi A k (F.PSl S l Y) = F.PSl S l (F.pi A k Y)
  | [], _ => rfl
  | j :: l, Y => by rw [PSl_cons, PSl_cons, F.pi_pi, pi_PSl A k S l]

lemma Vptr_PSl (S : Finset (Fin r)) :
    ∀ (l : List (Fin r)) (Y : Matrix ι ι ℂ), F.V.ptr (F.PSl S l Y) = F.PSl S l (F.V.ptr Y)
  | [], _ => rfl
  | j :: l, Y => by rw [PSl_cons, PSl_cons, F.Vptr_pi, Vptr_PSl S l]

lemma Phi_PSl {j : Fin r} (S : Finset (Fin r)) :
    ∀ (l : List (Fin r)), j ∉ l → ∀ Y, F.PSl S l (F.Phi j Y) = F.Phi j (F.PSl S l Y)
  | [], _, _ => rfl
  | k :: l, hj, Y => by
    rw [List.mem_cons, not_or] at hj
    rw [PSl_cons, PSl_cons, Phi_PSl S l hj.2, F.pi_Phi (Ne.symm hj.1)]

lemma gate_PSl {j : Fin r} (G S : Finset (Fin r)) (l : List (Fin r)) (hj : j ∉ l)
    (Y : Matrix ι ι ℂ) : F.PSl S l (F.gate G j Y) = F.gate G j (F.PSl S l Y) := by
  rw [gate_apply, gate_apply]
  split_ifs
  · exact F.Phi_PSl S l hj Y
  · rfl

lemma pi_conjL {j : Fin r} (A : Finset (Fin r)) :
    ∀ (l : List (Fin r)), j ∉ l → ∀ Y, F.pi A j (F.conjL l Y) = F.conjL l (F.pi A j Y)
  | [], _, _ => rfl
  | k :: l, hj, Y => by
    rw [List.mem_cons, not_or] at hj
    rw [conjL_cons, conjL_cons, pi_conjL A l hj.2, F.pi_Phi hj.1]

lemma conjL_filter_cons (G : Finset (Fin r)) (j : Fin r) (l : List (Fin r)) (Y : Matrix ι ι ℂ) :
    F.conjL ((j :: l).filter (· ∈ G)) Y = F.conjL (l.filter (· ∈ G)) (F.gate G j Y) := by
  rw [List.filter_cons, gate_apply]
  by_cases h : j ∈ G
  · simp only [h, decide_true, if_true, conjL_cons]
  · simp only [h, decide_false, if_false, Bool.false_eq_true]

/-- **Factorization** (Step 1 of the proof of prop:block): `P_T ∘ conjL_G ∘ P_S = Π_j (π^T_j Φ_j^{[j∈G]} π^S_j)` on the
sites of a duplicate-free list `l`. -/
lemma fact (G T S : Finset (Fin r)) :
    ∀ (l : List (Fin r)), l.Nodup → ∀ Y,
      F.PSl T l (F.conjL (l.filter (· ∈ G)) (F.PSl S l Y)) = F.conjPat G T S l Y
  | [], _, Y => rfl
  | j :: l, hl, Y => by
    rw [List.nodup_cons] at hl
    obtain ⟨hj, hl⟩ := hl
    have hjf : j ∉ l.filter (· ∈ G) := fun h => hj (List.mem_of_mem_filter h)
    rw [PSl_cons, PSl_cons, F.conjL_filter_cons, conjPat_cons, ← fact G T S l hl,
      F.pi_PSl, F.pi_conjL T _ hjf, step_apply]
    congr 2
    rw [F.pi_PSl S j S l Y, ← F.gate_PSl G S l hj, F.pi_PSl]

lemma PS_chan_PS (G T S : Finset (Fin r)) (Y : Matrix ι ι ℂ) :
    F.PS T (F.chan G (F.PS S Y)) = F.V.ptr (F.conjPat G T S (lI r) Y) := by
  unfold PS
  rw [chan_apply, ← F.Vptr_PSl, F.fact G T S (lI r) (lI_nodup r)]

/-! ### Norms -/

lemma hn_Phi (j : Fin r) (Y : Matrix ι ι ℂ) : hn (F.Phi j Y) = hn Y := by
  obtain ⟨-, h2⟩ := F.R_unitary j
  rw [Phi_apply, Matrix.mul_assoc, hn_mul_unitary_left h2, hn_mul_unitary_right h2]

variable [NeZero d]

lemma hn_pi_le (S : Finset (Fin r)) (j : Fin r) (Y : Matrix ι ι ℂ) : hn (F.pi S j Y) ≤ hn Y := by
  rw [pi_apply]
  split_ifs
  · exact hn_sub_ptr_le _ (F.hU j) Y
  · exact hn_ptr_le _ (F.hU j) Y

lemma hn_gate_le (G : Finset (Fin r)) (j : Fin r) (Y : Matrix ι ι ℂ) :
    hn (F.gate G j Y) ≤ hn Y := by
  rw [gate_apply]; split_ifs
  · rw [F.hn_Phi]
  · exact le_rfl

lemma hn_step_le (G T S : Finset (Fin r)) (j : Fin r) (Y : Matrix ι ι ℂ) :
    hn (F.step G T S j Y) ≤ hn Y :=
  (F.hn_pi_le _ _ _).trans ((F.hn_gate_le _ _ _).trans (F.hn_pi_le _ _ _))

lemma hn_conjPat_le (G T S : Finset (Fin r)) :
    ∀ (l : List (Fin r)) (Y : Matrix ι ι ℂ), hn (F.conjPat G T S l Y) ≤ hn Y
  | [], _ => le_rfl
  | j :: l, Y => by
    rw [conjPat_cons]
    exact (hn_conjPat_le G T S l _).trans (F.hn_step_le _ _ _ _ _)

lemma hn_conjL_le : ∀ (l : List (Fin r)) (Y : Matrix ι ι ℂ), hn (F.conjL l Y) ≤ hn Y
  | [], _ => le_rfl
  | j :: l, Y => by
    rw [conjL_cons]
    exact (hn_conjL_le l _).trans (le_of_eq (F.hn_Phi _ _))

lemma hn_PSl_le (S : Finset (Fin r)) :
    ∀ (l : List (Fin r)) (Y : Matrix ι ι ℂ), hn (F.PSl S l Y) ≤ hn Y
  | [], _ => le_rfl
  | j :: l, Y => by
    rw [PSl_cons]
    exact (F.hn_pi_le _ _ _).trans (hn_PSl_le S l Y)

lemma hn_Vptr_le [Nonempty n] (Y : Matrix ι ι ℂ) : hn (F.V.ptr Y) ≤ hn Y :=
  hn_ptr_le _ F.hV Y

lemma hn_chan_le [Nonempty n] (G : Finset (Fin r)) (Y : Matrix ι ι ℂ) :
    hn (F.chan G Y) ≤ hn Y :=
  (F.hn_Vptr_le _).trans (F.hn_conjL_le _ _)

/-! ### Degrees and the creation/erasure bounds -/

/-- The creation and erasure constant `κ(D) = ka (D + 2)` (lem:create(a), (b)). -/
def kap (D : ℕ) : ℝ := F.ka (D + 2)

lemma kap_nonneg (D : ℕ) : 0 ≤ F.kap D := F.ka_nonneg _

lemma kap_mono {D D' : ℕ} (h : D ≤ D') : F.kap D ≤ F.kap D' := F.ka_mono (by omega)

lemma ka_le_kap (D : ℕ) : F.ka D ≤ F.kap D := F.ka_mono (by omega)

/-- `R Y R^* = R^* Y R` (`R^* = -R`): "the same holds with `R` and `R^*` exchanged". -/
lemma conj_R_symm (j : Fin r) (Y : Matrix ι ι ℂ) :
    F.R j * Y * (F.R j)ᴴ = (F.R j)ᴴ * Y * F.R j := by
  rw [F.R_star]; simp [Matrix.neg_mul, Matrix.mul_neg]

/-- **lem:create(b)**, erasure: `‖τ_j(R_j^* Y R_j)‖ ≤ κ(D) ‖Y‖` for `Y` of degree `D` with
traceless letters at `j`; from (a) at degree `D + 2` by duality. -/
theorem erase (j : Fin r) (D : ℕ) {Y : Matrix ι ι ℂ} (hY : Y ∈ F.deg D)
    (hY0 : (F.U j).ptr Y = 0) :
    hn ((F.U j).ptr ((F.R j)ᴴ * Y * F.R j)) ≤ F.kap D * hn Y := by
  have hU' := F.hU j
  set R := F.R j with hRdef
  set M := (F.U j).ptr (Rᴴ * Y * R) with hM
  have hMdeg : M ∈ F.deg (D + 2) := F.ptr_deg j _ _ (F.Phi_deg j D Y hY)
  have hMU : (F.U j).Comm M := (F.U j).comm_ptr _
  set N := Rᴴ * M * R with hN
  have hk2 : hn (N - (F.U j).ptr N) ≤ F.kap D * hn M := F.create j (D + 2) M hMdeg hMU
  have hsq : hn M ^ 2 = (trace ((N - (F.U j).ptr N)ᴴ * Y)).re := by
    rw [hn_sq]
    congr 1
    calc trace (Mᴴ * M) = trace (Mᴴ * (Rᴴ * Y * R)) := by
          rw [hM, (F.U j).trace_conjTranspose_ptr hU', (F.U j).ptr_ptr]
      _ = trace ((R * M * Rᴴ)ᴴ * Y) := by
          rw [show Mᴴ * (Rᴴ * Y * R) = (Mᴴ * (Rᴴ * Y)) * R by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
          rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = trace (Nᴴ * Y) := by rw [hRdef, F.conj_R_symm]
      _ = trace ((N - (F.U j).ptr N)ᴴ * Y) := by
          rw [conjTranspose_sub, Matrix.sub_mul, trace_sub,
            ← (F.U j).trace_conjTranspose_ptr hU', hY0, Matrix.mul_zero, trace_zero, sub_zero]
  have h1 : hn M ^ 2 ≤ F.kap D * hn M * hn Y := by
    rw [hsq]
    calc (trace ((N - (F.U j).ptr N)ᴴ * Y)).re ≤ hn (N - (F.U j).ptr N) * hn Y := re_trace_le _ _
      _ ≤ F.kap D * hn M * hn Y := by gcongr; exact hn_nonneg _
  by_cases h0 : hn M = 0
  · rw [h0]; exact mul_nonneg (F.kap_nonneg D) (hn_nonneg _)
  · have hpos : 0 < hn M := lt_of_le_of_ne (hn_nonneg _) (Ne.symm h0)
    have h2 : hn M * hn M ≤ hn M * (F.kap D * hn Y) := by
      calc hn M * hn M = hn M ^ 2 := (sq _).symm
        _ ≤ F.kap D * hn M * hn Y := h1
        _ = hn M * (F.kap D * hn Y) := by ring
    exact le_of_mul_le_mul_left h2 hpos

lemma pi_mem_deg {D : ℕ} {Y : Matrix ι ι ℂ} (hY : Y ∈ F.deg D) (S : Finset (Fin r))
    (j : Fin r) : F.pi S j Y ∈ F.deg D := by
  have h := F.ptr_deg j D Y hY
  rw [pi_apply]; split_ifs
  · exact Submodule.sub_mem _ hY h
  · exact h

lemma PSl_mem_deg {D : ℕ} (S : Finset (Fin r)) :
    ∀ (l : List (Fin r)) {Y : Matrix ι ι ℂ}, Y ∈ F.deg D → F.PSl S l Y ∈ F.deg D
  | [], _, hY => hY
  | j :: l, _, hY => by rw [PSl_cons]; exact F.pi_mem_deg (PSl_mem_deg S l hY) S j

lemma Phi_mem_deg {D : ℕ} {Y : Matrix ι ι ℂ} (hY : Y ∈ F.deg D) (j : Fin r) :
    F.Phi j Y ∈ F.deg (D + 2) :=
  F.Phi_deg j D Y hY

/-- The identity-to-identity block: `‖τ_j(Φ_j τ_j Y) - τ_j Y‖ ≤ c(D) ‖Y‖`. -/
lemma ptr_Phi_ptr {D : ℕ} {Y : Matrix ι ι ℂ} (hY : Y ∈ F.deg D) (j : Fin r) :
    (F.U j).ptr (F.Phi j ((F.U j).ptr Y)) ∈ F.deg D ∧
    hn ((F.U j).ptr (F.Phi j ((F.U j).ptr Y)) - (F.U j).ptr Y) ≤ F.cdeg D * hn Y := by
  have hp := F.ptr_deg j D Y hY
  have hc := (F.U j).comm_ptr Y
  refine ⟨F.idb_deg j D _ hp hc, (F.idb j D _ hp hc).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (hn_ptr_le _ (F.hU j) Y) (F.cdeg_nonneg D)

lemma step_deg (G T S : Finset (Fin r)) (j : Fin r) {D : ℕ} {Y : Matrix ι ι ℂ}
    (hY : Y ∈ F.deg D) : F.step G T S j Y ∈ F.deg (D + if j ∈ S ∪ T then 2 else 0) := by
  rw [step_apply]
  by_cases hST : j ∈ S ∪ T
  · rw [if_pos hST]
    apply F.pi_mem_deg _ T j
    rw [gate_apply]; split_ifs
    · exact F.Phi_mem_deg (F.pi_mem_deg hY S j) j
    · exact F.deg_mono (by omega) (F.pi_mem_deg hY S j)
  · rw [if_neg hST, Nat.add_zero]
    rw [Finset.mem_union, not_or] at hST
    rw [pi_apply, pi_apply, if_neg hST.1, if_neg hST.2, gate_apply]
    split_ifs
    · exact (F.ptr_Phi_ptr hY j).1
    · rw [(F.U j).ptr_ptr]; exact F.ptr_deg j D Y hY

lemma step_bound (G T S : Finset (Fin r)) (j : Fin r) {D : ℕ} {Y : Matrix ι ι ℂ}
    (hY : Y ∈ F.deg D) :
    hn (F.step G T S j Y) ≤ (if j ∈ symmDiff S T then F.kap D else 1) * hn Y := by
  have hstar := F.hU j
  by_cases hD : j ∈ symmDiff S T
  · rw [if_pos hD]
    rw [Finset.mem_symmDiff] at hD
    rw [step_apply, pi_apply, pi_apply, gate_apply]
    rcases hD with ⟨hS, hT⟩ | ⟨hT, hS⟩
    · -- erasure
      rw [if_pos hS, if_neg hT]
      split_ifs
      · have h0 : (F.U j).ptr (Y - (F.U j).ptr Y) = 0 := by
          rw [MU.ptr_sub, (F.U j).ptr_ptr, sub_self]
        have hdeg : Y - (F.U j).ptr Y ∈ F.deg D :=
          Submodule.sub_mem _ hY (F.ptr_deg j D Y hY)
        refine (F.erase j D hdeg h0).trans ?_
        exact mul_le_mul_of_nonneg_left (hn_sub_ptr_le _ hstar Y) (F.kap_nonneg _)
      · rw [MU.ptr_sub, (F.U j).ptr_ptr, sub_self]
        simp only [hn, map_zero, norm_zero]
        exact mul_nonneg (F.kap_nonneg _) (hn_nonneg _)
    · -- creation
      rw [if_neg hS, if_pos hT]
      split_ifs
      · refine (F.create j D _ (F.ptr_deg j D Y hY) ((F.U j).comm_ptr Y)).trans ?_
        exact mul_le_mul (F.ka_le_kap D) (hn_ptr_le _ hstar Y) (hn_nonneg _) (F.kap_nonneg _)
      · rw [(F.U j).ptr_ptr, sub_self]
        simp only [hn, map_zero, norm_zero]
        exact mul_nonneg (F.kap_nonneg _) (hn_nonneg _)
  · rw [if_neg hD, one_mul]; exact F.hn_step_le _ _ _ _ _

lemma conjPat_deg (G T S : Finset (Fin r)) :
    ∀ (l : List (Fin r)) {D : ℕ} {Y : Matrix ι ι ℂ}, Y ∈ F.deg D →
      F.conjPat G T S l Y ∈ F.deg (D + 2 * cnt (S ∪ T) l)
  | [], _, _, hY => hY
  | j :: l, D, Y, hY => by
    rw [conjPat_cons]
    have h := conjPat_deg G T S l (F.step_deg G T S j hY)
    refine F.deg_mono (le_of_eq ?_) h
    rw [cnt_cons]; split_ifs <;> ring

lemma conjPat_bound (G T S : Finset (Fin r)) :
    ∀ (l : List (Fin r)) (D K : ℕ) (Y : Matrix ι ι ℂ), Y ∈ F.deg D →
      D + 2 * cnt (S ∪ T) l ≤ K →
      hn (F.conjPat G T S l Y) ≤ F.kap K ^ cnt (symmDiff S T) l * hn Y
  | [], _, _, _, _, _ => by simp
  | j :: l, D, K, Y, hY, hK => by
    rw [conjPat_cons]
    have hdeg := F.step_deg G T S j hY
    have hK' : (D + if j ∈ S ∪ T then 2 else 0) + 2 * cnt (S ∪ T) l ≤ K := by
      rw [cnt_cons] at hK; split_ifs at hK ⊢ <;> omega
    have hDK : D ≤ K := by omega
    refine (conjPat_bound G T S l _ K _ hdeg hK').trans ?_
    have hs := F.step_bound G T S j hY
    have hk := F.kap_mono hDK
    rw [cnt_cons, pow_add]
    have hp : 0 ≤ F.kap K ^ cnt (symmDiff S T) l := pow_nonneg (F.kap_nonneg _) _
    calc F.kap K ^ cnt (symmDiff S T) l * hn (F.step G T S j Y)
        ≤ F.kap K ^ cnt (symmDiff S T) l * ((if j ∈ symmDiff S T then F.kap D else 1) * hn Y) :=
          mul_le_mul_of_nonneg_left hs hp
      _ ≤ F.kap K ^ cnt (symmDiff S T) l * ((if j ∈ symmDiff S T then F.kap K else 1) * hn Y) := by
          apply mul_le_mul_of_nonneg_left _ hp
          split_ifs
          · exact mul_le_mul_of_nonneg_right hk (hn_nonneg _)
          · exact le_rfl
      _ = F.kap K ^ cnt (symmDiff S T) l * F.kap K ^ (if j ∈ symmDiff S T then 1 else 0)
            * hn Y := by
          split_ifs <;> ring

/-- Step 1 of the proof of prop:block: `‖P_T 𝒯_G P_S Y‖ ≤ κ(K)^{|S △ T|} ‖Y‖` for `Y`
of auxiliary degree `0` and `2|S ∪ T| ≤ K`. -/
theorem block_bound [Nonempty n] (G T S : Finset (Fin r)) {Y : Matrix ι ι ℂ}
    (hY : Y ∈ F.deg 0) {K : ℕ} (hK : 2 * (S ∪ T).card ≤ K) :
    hn (F.PS T (F.chan G (F.PS S Y))) ≤ F.kap K ^ (symmDiff S T).card * hn Y := by
  rw [PS_chan_PS]
  refine (F.hn_Vptr_le _).trans ?_
  have := F.conjPat_bound G T S (lI r) 0 K Y hY (by rw [cnt_lI]; omega)
  rwa [cnt_lI] at this

/-! ### Step 2: replacing the identity-to-identity blocks -/

lemma conjPat_replace (S : Finset (Fin r)) :
    ∀ (l : List (Fin r)) (D K : ℕ) (Y : Matrix ι ι ℂ), Y ∈ F.deg D →
      D + 2 * cnt S l ≤ K →
      hn (F.conjPat univ S S l Y - F.conjPat S S S l Y)
        ≤ (l.length : ℝ) * F.cdeg K * hn Y
  | [], _, _, _, _, _ => by simp [hn]
  | j :: l, D, K, Y, hY, hK => by
    have hc0 : (0 : ℝ) ≤ F.cdeg K := F.cdeg_nonneg K
    rw [conjPat_cons, conjPat_cons]
    set A := F.step univ S S j Y
    set B := F.step S S S j Y
    have hB : B ∈ F.deg (D + if j ∈ S ∪ S then 2 else 0) := F.step_deg S S S j hY
    rw [Finset.union_self] at hB
    have hK' : (D + if j ∈ S then 2 else 0) + 2 * cnt S l ≤ K := by
      rw [cnt_cons] at hK; split_ifs at hK ⊢ <;> omega
    have hAB : hn (A - B) ≤ F.cdeg K * hn Y := by
      by_cases hj : j ∈ S
      · simp only [A, B, step_apply, gate_apply, Finset.mem_univ, if_true, hj, sub_self]
        simp only [hn, map_zero, norm_zero]; exact mul_nonneg hc0 (hn_nonneg _)
      · simp only [A, B, step_apply, gate_apply, pi_apply, Finset.mem_univ, if_true, hj, if_false]
        rw [(F.U j).ptr_ptr]
        refine (F.ptr_Phi_ptr hY j).2.trans ?_
        apply mul_le_mul_of_nonneg_right _ (hn_nonneg _)
        exact F.cdeg_mono (by rw [cnt_cons] at hK; omega)
    have e : F.conjPat univ S S l A - F.conjPat S S S l B
        = F.conjPat univ S S l (A - B) + (F.conjPat univ S S l B - F.conjPat S S S l B) := by
      rw [map_sub]; abel
    rw [e]
    refine (hn_add_le _ _).trans ?_
    have h1 := (F.hn_conjPat_le univ S S l (A - B)).trans hAB
    have h2 := conjPat_replace S l _ K B hB hK'
    have hBY : hn B ≤ hn Y := F.hn_step_le _ _ _ _ _
    have h3 : (l.length : ℝ) * F.cdeg K * hn B ≤ (l.length : ℝ) * F.cdeg K * hn Y :=
      mul_le_mul_of_nonneg_left hBY (mul_nonneg (Nat.cast_nonneg _) hc0)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- Step 2 of the proof of prop:block: for `z ∈ Ran P_S` of auxiliary degree `0` and
`2|S| ≤ K`, `‖P_S 𝒯 z - P_S 𝒯_S z‖ ≤ r c(K) ‖z‖`, where `𝒯_S` is the channel of the gates
at the sites of `S` alone. -/
theorem diag_replace [Nonempty n] (S : Finset (Fin r)) {z : Matrix ι ι ℂ}
    (hz : z ∈ F.deg 0) (hzS : F.PS S z = z) {K : ℕ} (hK : 2 * S.card ≤ K) :
    hn (F.PS S (F.chan univ z) - F.PS S (F.chan S z)) ≤ (r : ℝ) * F.cdeg K * hn z := by
  have e1 : F.PS S (F.chan univ z) = F.V.ptr (F.conjPat univ S S (lI r) z) := by
    conv_lhs => rw [← hzS]
    exact F.PS_chan_PS _ _ _ _
  have e2 : F.PS S (F.chan S z) = F.V.ptr (F.conjPat S S S (lI r) z) := by
    conv_lhs => rw [← hzS]
    exact F.PS_chan_PS _ _ _ _
  rw [e1, e2, ← MU.ptr_sub]
  refine (F.hn_Vptr_le _).trans ?_
  have := F.conjPat_replace S (lI r) 0 K z hz (by rw [cnt_lI]; omega)
  rwa [length_lI] at this

end Frame

end Kpz.CurrentBound
