import Kpz.Rows.Finite.Commute
import Kpz.Rows.Finite.Hamiltonian
import Kpz.CurrentBound.BondCurrent
import Kpz.Lax.Ideal
import Kpz.Rows.Finite.Absorb

/-!
# `Kpz.Rows.Finite`: the finite-volume algebra of lem:row-K

On `(ℂ^d)^{⊗r}` let `H_I = Σ_{x=0}^{r-2} P_{x,x+1}` (`HI r`) and let
`⟨A, B⟩ = d^{-r} Tr(A^* B)` (`pairK`).

* `Tu_univ`: `Tu s u univ Y = τ_A(U^*(1 ⊗ Y)U)` with `U = Π_{j=r-1}^{0} R_j(u)` the plain
  gate product over `lI r` (the form of `(symGate s u).TcU`); `TuAdj_univ` likewise for the
  adjoint channel (`(symGate s u).TcA`); `pairK_Tu`: `⟨A, Tu B⟩ = ⟨TuAdj A, B⟩`.
* `ptr_Rsu`, `ptr_Rsu_re`: the partial trace over site `j` replaces `R_j(u)` by the scalar
  `(u + i(s/d - (s-1)/2))/√W(u)`.
* `rowK_pair`: `⟨[H_I, F], 𝒯^{(s,u)} O⟩ = ⟨F, 𝒯^{(s,u)} [H_I, O]⟩` when `F` and `O` act
  trivially on the boundary sites `0` and `r-1` (the algebraic core of lem:row-K).
* `rowK_pair_adj`: the same for the adjoint channel `TuAdj s u Y = τ_A(U(1 ⊗ Y)U^*)`.
* `continuity`: `i[H_I, q_x] = j_{x-1} - j_x` at interior sites, in `Kpz.Lax`'s `jcur`
  convention (`charge_current_i`: `[H_I, q_x] = i(j_x - j_{x-1})`, lem:charge-current(i);
  `continuity_x`: the `xcur` form).
* `absorbBound_form`: prop:absorption with explicit constants, in the form of
  `Kpz.Rows.absorption`.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset

namespace Kpz.Rows.Finite

open Kpz.CurrentBound

open Kpz.Lax

/-! ### Partial trace over the auxiliary factor -/

section PtrA

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma ptrA_siteHom_mul (X : Matrix β β ℂ) (M : Matrix (α × β) (α × β) ℂ) :
    ptrA (siteHom α β X * M) = X * ptrA M := by
  ext c c'
  simp [ptrA, Matrix.mul_apply, siteHom_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => by ring

lemma ptrA_mul_siteHom (X : Matrix β β ℂ) (M : Matrix (α × β) (α × β) ℂ) :
    ptrA (M * siteHom α β X) = ptrA M * X := by
  ext c c'
  simp [ptrA, Matrix.mul_apply, siteHom_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => by ring

lemma conjTranspose_ptrA (M : Matrix (α × β) (α × β) ℂ) : (ptrA M)ᴴ = ptrA Mᴴ := by
  ext c c'
  simp [ptrA, conjTranspose_apply, star_sum]

lemma trace_mul_ptrA (X : Matrix β β ℂ) (M : Matrix (α × β) (α × β) ℂ) :
    trace (X * ptrA M) = (Fintype.card α : ℂ)⁻¹ * trace (siteHom α β X * M) := by
  rw [← ptrA_siteHom_mul, trace_ptrA]

end PtrA

/-! ### The interval Hamiltonian, the pairing, the adjoint channel -/

section Ham

variable {d : ℕ} [NeZero d] {r : ℕ}

/-- The adjoint channel `Y ↦ τ_A(U_G(u)(1 ⊗ Y)U_G(u)^*)`. -/
def TuAdj (s : ℕ) (u : ℝ) (G : Finset (Fin r)) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    Matrix (Cfg d r) (Cfg d r) ℂ :=
  ptrA (UGu s u G * siteHom (SymIdx d s) (Cfg d r) Y * (UGu s u G)ᴴ)

/-- `TuAdj` is the adjoint of `Tu` for the pairing (trace property). -/
lemma pairK_Tu (s : ℕ) (u : ℝ) (G : Finset (Fin r)) (A B : Matrix (Cfg d r) (Cfg d r) ℂ) :
    pairK A (Tu s u G B) = pairK (TuAdj s u G A) B := by
  unfold pairK Tu TuAdj
  apply congrArg (((d : ℂ) ^ r)⁻¹ * ·)
  set U := UGu (d := d) s u G
  rw [trace_mul_ptrA, conjTranspose_ptrA, trace_mul_comm (ptrA _) B, trace_mul_ptrA]
  apply congrArg ((Fintype.card (SymIdx d s) : ℂ)⁻¹ * ·)
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_siteHom]
  calc _ = trace ((siteHom (SymIdx d s) (Cfg d r) Aᴴ * Uᴴ)
        * (siteHom (SymIdx d s) (Cfg d r) B * U)) := by simp only [Matrix.mul_assoc]
    _ = trace ((siteHom (SymIdx d s) (Cfg d r) B * U)
        * (siteHom (SymIdx d s) (Cfg d r) Aᴴ * Uᴴ)) := trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- `Tu s u univ` is the plain gate product `R_{r-1}(u) ⋯ R_0(u)` (`(symGate s u).TcU`). -/
lemma UGu_univ (s : ℕ) (u : ℝ) :
    UGu (d := d) s u (univ : Finset (Fin r)) = ((lI r).map (Rsu (d := d) s u)).prod := by
  unfold UGu
  congr 2
  exact List.filter_eq_self.mpr fun j _ => by simp

lemma Tu_univ (s : ℕ) (u : ℝ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    Tu s u univ Y = ptrA ((((lI r).map (Rsu (d := d) s u)).prod)ᴴ
      * siteHom (SymIdx d s) (Cfg d r) Y * ((lI r).map (Rsu (d := d) s u)).prod) := by
  unfold Tu; rw [UGu_univ]

lemma TuAdj_univ (s : ℕ) (u : ℝ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    TuAdj s u univ Y = ptrA (((lI r).map (Rsu (d := d) s u)).prod
      * siteHom (SymIdx d s) (Cfg d r) Y * (((lI r).map (Rsu (d := d) s u)).prod)ᴴ) := by
  unfold TuAdj; rw [UGu_univ]

end Ham

/-! ### The core identity on `Aux_s ⊗ (ℂ^d)^{⊗(n+1)}` -/

section Core

open Fin.NatCast

variable {d s : ℕ} [NeZero d] {n : ℕ}

lemma natCast_ne {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (h : i ≠ j) :
    (i : Fin (n + 1)) ≠ (j : Fin (n + 1)) := by
  intro e; apply h
  have := congrArg Fin.val e
  rwa [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at this

variable (d s n) in
/-- The sites as an `ℕ`-indexed family, the form used by `Kpz.Lax`'s `telescoping`. -/
def sigS (k : ℕ) : MU (Matrix (Big d s (n + 1)) (Big d s (n + 1)) ℂ) (Fin d) :=
  (Fc d s (n + 1)).U (k : Fin (n + 1))

lemma Uprod_eq_list {A : Type*} [Ring A] [Algebra ℂ A] {L : GlRel A d s}
    (σ : ℕ → MU A (Fin d)) (u : ℝ) (k : ℕ) :
    Uprod L σ u k = (((List.range k).reverse).map (fun i => Rop L (σ i) u)).prod := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Uprod_succ, ih, List.range_succ, List.reverse_append]; simp

lemma Uprod_sig (u : ℝ) :
    Uprod (Lc d s (n + 1)) (sigS d s n) u (n + 1) = UGu (d := d) s u univ := by
  have hr : (List.finRange (n + 1)).map Fin.val = List.range (n + 1) := by
    apply List.ext_getElem <;> simp
  rw [Uprod_eq_list, UGu_univ, lI, ← hr, ← List.map_reverse, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro x _
  simp [sigS, Rsu, Fin.cast_val_eq_self]

lemma swap_map {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (U V : MU A (Fin d)) (f : A →ₐ[ℂ] B) : swap (U.map f) (V.map f) = f (swap U V) := by
  simp only [Kpz.Lax.swap, MU.map_E, map_sum, map_mul]

lemma HI_succ :
    HI d (n + 1) = ∑ x ∈ range n, Psw ((x : ℕ) : Fin (n + 1)) ((x + 1 : ℕ) : Fin (n + 1)) := by
  unfold HI
  rw [Fin.sum_univ_castSucc, dif_neg (by simp), add_zero,
    ← Fin.sum_univ_eq_sum_range (fun x => Psw ((x : ℕ) : Fin (n + 1)) ((x + 1 : ℕ) : Fin (n + 1))) n]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  rw [dif_pos (by rw [Fin.coe_castSucc]; omega)]
  have e1 : (i.castSucc : Fin (n + 1)) = ((i : ℕ) : Fin (n + 1)) :=
    Fin.ext (by rw [Fin.coe_castSucc, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)])
  have e2 : (⟨i.castSucc.val + 1, by rw [Fin.coe_castSucc]; omega⟩ : Fin (n + 1))
      = ((i.val + 1 : ℕ) : Fin (n + 1)) :=
    Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]; simp)
  exact congrArg₂ Psw e1 e2

lemma Hsum_sig : Hsum (sigS d s n) n = siteHom (SymIdx d s) (Cfg d (n + 1)) (HI d (n + 1)) := by
  rw [HI_succ, map_sum]
  unfold Hsum
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Psw, ← swap_map]
  rfl

/-- eq:telescoping for the interval `[0, n]`, in terms of `UGu` and `HI`. -/
lemma tel (u : ℝ) :
    Complex.I • (siteHom (SymIdx d s) (Cfg d (n + 1)) (HI d (n + 1)) * UGu (d := d) s u univ
        - UGu (d := d) s u univ * siteHom (SymIdx d s) (Cfg d (n + 1)) (HI d (n + 1)))
      = (((Real.sqrt (Kpz.Wu s u))⁻¹ : ℝ) : ℂ) •
        ((Rsu (d := d) s u (Fin.last n))ᴴ * UGu s u univ - UGu s u univ * (Rsu s u 0)ᴴ) := by
  have h := telescoping (Lc_star (d := d) (s := s) (r := (n + 1))) (sigS d s n) u n
    (fun i j hi hj hij => (Fc d s (n + 1)).hUU _ _ (natCast_ne hi hj hij))
    (fun i _ => (Lc_Uc (d := d) (s := s) (r := (n + 1))) _) (fun i _ => (Uc_star (d := d) (s := s) (r := (n + 1))) _)
  rw [Hsum_sig, Uprod_sig] at h
  have e0 : Rop (Lc d s (n + 1)) (sigS d s n 0) u = Rsu s u 0 := by simp [sigS, Rsu]
  have en : Rop (Lc d s (n + 1)) (sigS d s n n) u = Rsu s u (Fin.last n) := by
    simp [sigS, Rsu, Fin.natCast_eq_last]
  rw [e0, en, star_eq_conjTranspose, star_eq_conjTranspose] at h
  exact h

lemma siteComm_map {r : ℕ} {j : Fin r} {X : Matrix (Cfg d r) (Cfg d r) ℂ}
    (hX : (siteMU j).Comm X) : ((Fc d s r).U j).Comm (siteHom (SymIdx d s) (Cfg d r) X) := by
  intro a b
  change siteHom _ _ X * siteHom _ _ ((siteMU j).E a b)
    = siteHom _ _ ((siteMU j).E a b) * siteHom _ _ X
  rw [← map_mul, ← map_mul, hX a b]

lemma comm_Rsu_siteHom {r : ℕ} {j : Fin r} {X : Matrix (Cfg d r) (Cfg d r) ℂ}
    (hX : (siteMU j).Comm X) (u : ℝ) :
    Commute (siteHom (SymIdx d s) (Cfg d r) X) (Rsu (d := d) s u j) :=
  comm_Rop (fun a b => by exact (aux_site_comm ((symRep d s).g a b) X).symm)
    (fun a b => siteComm_map hX a b) u

variable (d s n) in
/-- `R_n(u) ⋯ R_1(u)`. -/
def Vtail (u : ℝ) : Matrix (Big d s (n + 1)) (Big d s (n + 1)) ℂ :=
  ((((List.finRange n).map Fin.succ).reverse).map (Rsu (d := d) s u)).prod

lemma UGu_split (u : ℝ) :
    UGu (d := d) s u (univ : Finset (Fin (n + 1))) = Vtail d s n u * Rsu s u 0 := by
  rw [UGu_univ, lI, List.finRange_succ, List.reverse_cons, List.map_append, List.prod_append]
  simp [Vtail]

lemma site0_Vtail (u : ℝ) : ((Fc d s (n + 1)).U 0).Comm (Vtail d s n u) := by
  intro a b
  have : Commute (((Fc d s (n + 1)).U 0).E a b) (Vtail d s n u) := by
    apply Commute.list_prod_right
    intro x hx
    simp only [List.mem_map, List.mem_reverse] at hx
    obtain ⟨j, ⟨i, _, rfl⟩, rfl⟩ := hx
    exact comm_Rop (fun c e => ((Lc_Uc (d := d) (s := s) (r := (n + 1))) 0 c e a b).symm)
      (fun c e => (Fc d s (n + 1)).hUU 0 i.succ (Fin.succ_ne_zero i).symm a b c e) u
  exact this.eq.symm

/-- The partial trace over site `j` replaces `R_j(u)` by the scalar
`τ_j(R_j(u)) = (u + i(s/d - (s-1)/2))/√W(u)`. -/
lemma ptr_Rsu {r : ℕ} (u : ℝ) (j : Fin r) :
    ((Fc d s r).U j).ptr (Rsu (d := d) s u j)
      = ((((Real.sqrt (Kpz.Wu s u))⁻¹ : ℝ) : ℂ)
          * ((u : ℂ) + Complex.I * ((s : ℂ) / d - ((s : ℂ) - 1) / 2)))
        • (1 : Matrix (Big d s r) (Big d s r) ℂ) := by
  unfold Rsu Rop
  simp only [Fc_U]
  rw [MU.ptr_smul, MU.ptr_add, MU.ptr_smul, MU.ptr_smul,
    (Uc d s r j).ptr_of_comm (Uc d s r j).comm_one, ptr_Z (Lc_Uc (d := d) (s := s) (r := r) j)]
  module

/-- The real part of `τ_j(R_j(u))` is `u/√W(u)`. -/
lemma ptr_Rsu_re (u : ℝ) :
    ((((Real.sqrt (Kpz.Wu s u))⁻¹ : ℝ) : ℂ)
        * ((u : ℂ) + Complex.I * ((s : ℂ) / d - ((s : ℂ) - 1) / 2))).re
      = (Real.sqrt (Kpz.Wu s u))⁻¹ * u := by
  have h : ((s : ℂ) / d - ((s : ℂ) - 1) / 2) = (((s : ℝ) / d - ((s : ℝ) - 1) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h, Complex.re_ofReal_mul]
  simp

lemma Rsu_add_star {r : ℕ} (u : ℝ) (j : Fin r) :
    Rsu (d := d) s u j + (Rsu s u j)ᴴ
      = ((2 : ℂ) * (((Real.sqrt (Kpz.Wu s u))⁻¹ : ℝ) : ℂ) * u) • (1 : Matrix (Big d s r) (Big d s r) ℂ) := by
  rw [← star_eq_conjTranspose]
  unfold Rsu
  simp only [Fc_U]
  rw [star_R (Lc_star (d := d) (s := s) (r := r)) ((Uc_star (d := d) (s := s) (r := r)) j) ((Lc_Uc (d := d) (s := s) (r := r)) j)]
  unfold Rop
  module

lemma Rsu_mul_star {r : ℕ} (u : ℝ) (j : Fin r) : Rsu (d := d) s u j * (Rsu s u j)ᴴ = 1 := by
  rw [← star_eq_conjTranspose]
  exact R_mul_star_R (Lc_star (d := d) (s := s) (r := r)) ((Uc_star (d := d) (s := s) (r := r)) j) ((Lc_Uc (d := d) (s := s) (r := r)) j) u

/-- The algebraic core of lem:row-K on `Aux_s ⊗ (ℂ^d)^{⊗(n+1)}`: with `G = 1 ⊗ F`,
`Ô = 1 ⊗ O`, `U = R_n(u)⋯R_0(u)`, `H = 1 ⊗ H_I`,
`Tr(G [H, U^*ÔU]) = Tr(G U^*[H, Ô]U)` when `F` acts trivially on site `0` and `O` on sites
`0` and `n`. -/
theorem core_trace (u : ℝ) {F O : Matrix (Cfg d (n + 1)) (Cfg d (n + 1)) ℂ}
    (hF : (siteMU 0).Comm F) (hO0 : (siteMU 0).Comm O) (hOn : (siteMU (Fin.last n)).Comm O) :
    trace (siteHom (SymIdx d s) (Cfg d (n + 1)) F
        * (siteHom (SymIdx d s) (Cfg d (n + 1)) (HI d (n + 1))
            * ((UGu (d := d) s u univ)ᴴ * siteHom (SymIdx d s) (Cfg d (n + 1)) O * UGu s u univ)
          - (UGu (d := d) s u univ)ᴴ * siteHom (SymIdx d s) (Cfg d (n + 1)) O * UGu s u univ
            * siteHom (SymIdx d s) (Cfg d (n + 1)) (HI d (n + 1))))
      = trace (siteHom (SymIdx d s) (Cfg d (n + 1)) F
        * ((UGu (d := d) s u univ)ᴴ
          * (siteHom (SymIdx d s) (Cfg d (n + 1)) (HI d (n + 1))
              * siteHom (SymIdx d s) (Cfg d (n + 1)) O
            - siteHom (SymIdx d s) (Cfg d (n + 1)) O
              * siteHom (SymIdx d s) (Cfg d (n + 1)) (HI d (n + 1)))
          * UGu s u univ)) := by
  have htel := tel (d := d) (s := s) (n := n) u
  have hsplit := UGu_split (d := d) (s := s) (n := n) u
  have hRn := Rsu_add_star (d := d) (s := s) u (Fin.last n)
  have hR0u := Rsu_mul_star (d := d) (s := s) u (0 : Fin (n + 1))
  have hp0 := ptr_Rsu (d := d) (s := s) u (0 : Fin (n + 1))
  have hR0s := Rsu_add_star (d := d) (s := s) u (0 : Fin (n + 1))
  have hRnO : Commute (siteHom (SymIdx d s) (Cfg d (n + 1)) O) (Rsu (d := d) s u (Fin.last n)) :=
    comm_Rsu_siteHom hOn u
  have hGR : Commute (siteHom (SymIdx d s) (Cfg d (n + 1)) F) (Rsu (d := d) s u 0) :=
    comm_Rsu_siteHom hF u
  have hV := site0_Vtail (d := d) (s := s) (n := n) u
  set P0 := (Fc d s (n + 1)).U 0
  set U := UGu (d := d) s u (univ : Finset (Fin (n + 1)))
  set H := siteHom (SymIdx d s) (Cfg d (n + 1)) (HI d (n + 1)) with hHdef
  set Oh := siteHom (SymIdx d s) (Cfg d (n + 1)) O with hOdef
  set G := siteHom (SymIdx d s) (Cfg d (n + 1)) F with hGdef
  set R0 := Rsu (d := d) s u (0 : Fin (n + 1))
  set Rn := Rsu (d := d) s u (Fin.last n)
  set V := Vtail d s n u
  set w : ℂ := (((Real.sqrt (Kpz.Wu s u))⁻¹ : ℝ) : ℂ) with hw
  have hH : Hᴴ = H := by rw [hHdef, conjTranspose_siteHom, HI_conjTranspose]
  set Δ := Rnᴴ * U - U * R0ᴴ with hΔ
  have hK : H * U - U * H = (-Complex.I * w) • Δ := by
    rw [← smul_smul, ← htel, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hK' : H * Uᴴ - Uᴴ * H = (-Complex.I * w) • Δᴴ := by
    have h := congrArg conjTranspose hK
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hH, conjTranspose_smul] at h
    have hs : star (-Complex.I * w) = Complex.I * w := by
      rw [hw]; simp [Complex.conj_ofReal]
    rw [hs] at h
    rw [← neg_sub, h, ← neg_smul, neg_mul]
  have hD : H * (Uᴴ * Oh * U) - Uᴴ * Oh * U * H - Uᴴ * (H * Oh - Oh * H) * U
      = (H * Uᴴ - Uᴴ * H) * Oh * U + Uᴴ * Oh * (H * U - U * H) := by noncomm_ring
  rw [hK, hK'] at hD
  rw [← sub_eq_zero, ← trace_sub, ← Matrix.mul_sub, hD]
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_add, Matrix.mul_smul, trace_smul]
  refine smul_eq_zero_of_right _ ?_
  -- `E = Δ^*ÔU + U^*ÔΔ = U^*Ô(R_n + R_n^*)U - R_0 Y - Y R_0^*`
  have hE : Δᴴ * Oh * U + Uᴴ * Oh * Δ
      = Uᴴ * Oh * (Rn + Rnᴴ) * U - R0 * (Uᴴ * Oh * U) - Uᴴ * Oh * U * R0ᴴ := by
    have h1 : Δᴴ * Oh * U + Uᴴ * Oh * Δ
        - (Uᴴ * Oh * (Rn + Rnᴴ) * U - R0 * (Uᴴ * Oh * U) - Uᴴ * Oh * U * R0ᴴ)
        = Uᴴ * (Rn * Oh - Oh * Rn) * U := by
      rw [hΔ, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul]
      simp only [conjTranspose_conjTranspose]
      noncomm_ring
    rw [hRnO.eq, sub_self, Matrix.mul_zero, Matrix.zero_mul, sub_eq_zero] at h1
    exact h1
  rw [hE, hRn]
  -- `U = V R_0`, `Y = R_0^* Y' R_0`
  set Y' := Vᴴ * Oh * V with hY'
  have hY : Uᴴ * Oh * U = R0ᴴ * Y' * R0 := by
    rw [hsplit, conjTranspose_mul, hY']; simp only [Matrix.mul_assoc]
  have hY1 : R0 * (Uᴴ * Oh * U) = Y' * R0 := by
    rw [hY, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR0u, Matrix.one_mul]
  have hY2 : Uᴴ * Oh * U * R0ᴴ = R0ᴴ * Y' := by
    rw [hY, Matrix.mul_assoc, hR0u, Matrix.mul_one]
  have hmid : Uᴴ * Oh * (((2 : ℂ) * w * u) • (1 : Matrix (Big d s (n + 1)) (Big d s (n + 1)) ℂ)) * U
      = ((2 : ℂ) * w * u) • (R0ᴴ * Y' * R0) := by
    rw [Matrix.mul_smul, Matrix.mul_one, smul_mul_assoc, hY]
  rw [hY1, hY2, hmid]
  -- commutation with site `0`
  have hcG : P0.Comm G := siteComm_map hF
  have hcY' : P0.Comm Y' := by
    have hVs : P0.Comm Vᴴ := comm_conjTranspose_of
      (fun a b => by rw [← star_eq_conjTranspose]; exact (Uc_star (d := d) (s := s) (r := (n + 1))) 0 a b) hV
    exact P0.comm_mul (P0.comm_mul hVs (siteComm_map hO0)) hV
  have hcGY : P0.Comm (G * Y') := P0.comm_mul hcG hcY'
  -- the three traces
  set a : ℂ := w * ((u : ℂ) + Complex.I * ((s : ℂ) / d - ((s : ℂ) - 1) / 2)) with ha
  have hp0s : P0.ptr R0ᴴ = ((2 : ℂ) * w * u - a) • 1 := by
    have : R0ᴴ = ((2 : ℂ) * w * u) • 1 - R0 := by rw [← hR0s]; abel
    rw [this, P0.ptr_sub, P0.ptr_smul, P0.ptr_of_comm P0.comm_one, hp0, sub_smul]
  have T1 : trace (G * (Y' * R0)) = a * trace (G * Y') := by
    rw [← Matrix.mul_assoc, ← P0.trace_ptr, P0.ptr_mul_left hcGY, hp0, Matrix.mul_smul,
      Matrix.mul_one, trace_smul, smul_eq_mul]
  have T2 : trace (G * (R0ᴴ * Y')) = ((2 : ℂ) * w * u - a) * trace (G * Y') := by
    rw [← Matrix.mul_assoc, ← P0.trace_ptr, P0.ptr_mul_right hcY', P0.ptr_mul_left hcG, hp0s,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, trace_smul, smul_eq_mul]
  have T3 : trace (G * (R0ᴴ * Y' * R0)) = trace (G * Y') := by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← hGR.eq, Matrix.mul_assoc G R0, hR0u, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_smul, trace_smul,
    smul_eq_mul, T1, T2, T3]
  ring

end Core

/-! ### lem:row-K in finite volume -/

section Main

variable {d : ℕ} [NeZero d] {r : ℕ}

lemma ptrA_sub' {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M N : Matrix (α × β) (α × β) ℂ) : ptrA (M - N) = ptrA M - ptrA N := by
  ext c c'
  simp [ptrA, Finset.sum_sub_distrib, mul_sub]

lemma HI_zero : HI d 0 = 0 := by simp [HI]

/-- The algebraic core of lem:row-K in finite volume: if `F` and `O` act
trivially on the boundary sites `0` and `r-1`, then
`⟨[H_I, F], 𝒯^{(s,u)} O⟩ = ⟨F, 𝒯^{(s,u)} [H_I, O]⟩` for every rapidity `u`. -/
theorem rowK_pair (s : ℕ) (u : ℝ) {F O : Matrix (Cfg d r) (Cfg d r) ℂ}
    (hF : ∀ j : Fin r, (j.val = 0 ∨ j.val + 1 = r) → (siteMU j).Comm F)
    (hO : ∀ j : Fin r, (j.val = 0 ∨ j.val + 1 = r) → (siteMU j).Comm O) :
    pairK (HI d r * F - F * HI d r) (Tu s u univ O)
      = pairK F (Tu s u univ (HI d r * O - O * HI d r)) := by
  cases r with
  | zero =>
    simp only [HI_zero, Matrix.zero_mul, Matrix.mul_zero, sub_self, pairK, Tu, map_zero,
      conjTranspose_zero]
    have : ptrA (0 : Matrix (Big d s 0) (Big d s 0) ℂ) = 0 := by ext c c'; simp [ptrA]
    rw [this]; simp
  | succ n =>
    unfold pairK
    apply congrArg (((d : ℂ) ^ (n + 1))⁻¹ * ·)
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, HI_conjTranspose]
    have e1 : trace ((Fᴴ * HI d (n + 1) - HI d (n + 1) * Fᴴ) * Tu s u univ O)
        = trace (Fᴴ * (HI d (n + 1) * Tu s u univ O - Tu s u univ O * HI d (n + 1))) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_assoc,
        Matrix.mul_assoc, trace_mul_comm (HI d (n + 1)) (Fᴴ * Tu s u univ O), Matrix.mul_assoc]
    rw [e1]
    unfold Tu
    rw [← ptrA_siteHom_mul, ← ptrA_mul_siteHom, ← ptrA_sub', trace_mul_ptrA, trace_mul_ptrA,
      map_sub, map_mul, map_mul]
    apply congrArg ((Fintype.card (SymIdx d s) : ℂ)⁻¹ * ·)
    have hF0 : (siteMU (0 : Fin (n + 1))).Comm Fᴴ :=
      comm_conjTranspose_of (siteMU_star 0) (hF 0 (Or.inl (by simp)))
    have h := core_trace (d := d) (s := s) u hF0 (hO 0 (Or.inl (by simp)))
      (hO (Fin.last n) (Or.inr (by simp)))
    simpa only [Matrix.mul_assoc] using h

/-- lem:row-K for the adjoint channel `Y ↦ τ_A(U(1 ⊗ Y)U^*)`. -/
theorem rowK_pair_adj (s : ℕ) (u : ℝ) {F O : Matrix (Cfg d r) (Cfg d r) ℂ}
    (hF : ∀ j : Fin r, (j.val = 0 ∨ j.val + 1 = r) → (siteMU j).Comm F)
    (hO : ∀ j : Fin r, (j.val = 0 ∨ j.val + 1 = r) → (siteMU j).Comm O) :
    pairK (HI d r * F - F * HI d r) (TuAdj s u univ O)
      = pairK F (TuAdj s u univ (HI d r * O - O * HI d r)) := by
  rw [pairK_swap, ← pairK_Tu, ← rowK_pair s u hO hF, pairK_Tu, ← pairK_swap]

end Main

/-! ### prop:absorption with explicit constants -/

section Plug

variable {d : ℕ} [NeZero d]

/-- prop:absorption with `C = √2`, `c = log 2/(2 C_d)` (from `absorb_conjL'` with `l1 = []`),
in the form of `Kpz.Rows.Gate.Absorbs`. -/
theorem absorbBound_form (hd : 2 ≤ d) (t n : ℕ) (ht : 1 ≤ t)
    (l : List (Fin n)) (hl : l.Nodup) (Y : Matrix (Big d t n) (Big d t n) ℂ)
    (hY : ∀ j ∈ l, ((Fc d t n).U j).Comm Y) :
    hn (((Fc d t n).Ul l)ᴴ * Y * (Fc d t n).Ul l
        - siteHom (SymIdx d t) (Cfg d n) (ptrA (((Fc d t n).Ul l)ᴴ * Y * (Fc d t n).Ul l)))
      ≤ Real.sqrt 2 * Real.exp (-((Real.log 2 / (2 * Cab d)) * l.length / Lsec t)) * hn Y := by
  have h := absorb_conjL' (r := n) hd ht [] l (by simpa using hl) Y hY
  rw [List.nil_append, Frame.conjL_eq, Vptr_eq] at h
  have hC := Cab_pos (d := d)
  have hL : 0 < Lsec t := lt_of_lt_of_le one_pos (one_le_Lsec ht)
  have hexp : Real.exp (-(Real.log 2) * l.length / (Cab d * Lsec t))
      = Real.exp (-((Real.log 2 / (2 * Cab d)) * l.length / Lsec t)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    field_simp <;> ring
  rw [hexp] at h
  refine (pow_le_pow_iff_left₀ (hn_nonneg _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) (hn_nonneg _))
    two_ne_zero).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  exact h

end Plug

end Kpz.Rows.Finite
