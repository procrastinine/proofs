import Kpz.Rows.Finite.Models
import Kpz.CurrentBound.Channel

/-!
# lem:row-powers in finite volume

For `r` sites and `n` registers, with `𝐕_j = R^{(n-1)}_j ⋯ R^{(0)}_j` (`Vj`) and
`𝐔 = 𝐕_{r-1} ⋯ 𝐕_0` (`Ubig`):

* `row_powers` — `|Reg| Tr(O^* 𝒯_I^n Y) = Tr((1 ⊗ O)^* 𝐔^*(1 ⊗ Y)𝐔)` for all `O, Y ∈ Alg_I`,
  where `𝒯_I = Tc univ` is `Kpz.Lax`'s zero-rapidity channel (eq:finite-channel).

Proof: the channel of register `k` acting on `1 ⊗ Y` is `1 ⊗ 𝒯_I Y` (`chan_reg`); partial traces
over different registers commute with the gates of the other registers; and the double product
of gates can be reordered from rows (`U^{(n-1)} ⋯ U^{(0)}`) to columns (`𝐕_{r-1} ⋯ 𝐕_0`) since
gates of different registers at different sites commute (`grid_prod`).
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker

namespace Kpz.Rows.Finite

open Kpz.CurrentBound

open Kpz.Lax

/-! ### Reordering a grid of commuting factors -/

section Grid

variable {M : Type*} [Monoid M]

lemma list_prod_mul_distrib {α : Type*} (x y : α → M) (L : List α) (hL : L.Nodup)
    (h : ∀ a ∈ L, ∀ a' ∈ L, a ≠ a' → Commute (y a) (x a')) :
    (L.map (fun a => x a * y a)).prod = (L.map x).prod * (L.map y).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    have ih' := ih hL.2 (fun b hb b' hb' hbb => h b (List.mem_cons_of_mem _ hb) b'
      (List.mem_cons_of_mem _ hb') hbb)
    simp only [List.map_cons, List.prod_cons]
    rw [ih']
    have hc : Commute (y a) (L.map x).prod := by
      refine Commute.list_prod_right _ _ fun z hz => ?_
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hz
      exact h a (List.mem_cons_self) a' (List.mem_cons_of_mem _ ha')
        (fun e => hL.1 (e ▸ ha'))
    simp only [mul_assoc]
    rw [← mul_assoc (y a), hc.eq, mul_assoc]

/-- Rows to columns: `Π_b Π_a f a b = Π_a Π_b f a b` when factors with different `a` and
different `b` commute. -/
lemma grid_prod {α β : Type*} (f : α → β → M) (L1 : List β) (L2 : List α) (h1 : L1.Nodup)
    (h2 : L2.Nodup) (hc : ∀ a a' b b', a ≠ a' → b ≠ b' → Commute (f a b) (f a' b')) :
    (L1.map (fun b => (L2.map (fun a => f a b)).prod)).prod
      = (L2.map (fun a => (L1.map (fun b => f a b)).prod)).prod := by
  induction L1 with
  | nil => simp
  | cons b L1 ih =>
    rw [List.nodup_cons] at h1
    simp only [List.map_cons, List.prod_cons]
    rw [ih h1.2]
    rw [list_prod_mul_distrib (fun a => f a b) (fun a => (L1.map (fun b => f a b)).prod) L2 h2]
    intro a _ a' _ haa
    refine Commute.list_prod_left _ _ fun z hz => ?_
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hz
    exact hc a a' b' b haa (fun e => h1.1 (e ▸ hb'))

end Grid

variable {d s n r : ℕ} [NeZero d]

/-! ### Rows of gates -/

/-- The row of register `k`: `U^{(k)} = R^{(k)}_{r-1} ⋯ R^{(k)}_0`. -/
def Urow (k : Fin n) : MR d s n r :=
  (((List.finRange r).reverse).map (fun j => Rb (d := d) (s := s) k j)).prod

/-- `𝐔 = 𝐕_{r-1} ⋯ 𝐕_0`. -/
def Ubig (d s n r : ℕ) [NeZero d] : MR d s n r :=
  (((List.finRange r).reverse).map (Vj (d := d) (s := s) (n := n))).prod

lemma rEmb_UG (k : Fin n) : rEmb k (UG (d := d) (s := s) (r := r) univ) = Urow k := by
  have hf : (lI r).filter (· ∈ (univ : Finset (Fin r))) = lI r :=
    List.filter_eq_self.mpr (fun a _ => by simp)
  rw [UG, hf, Frame.Ul, map_list_prod, List.map_map, Urow, lI]
  congr 1
  apply List.map_congr_left
  intro j _
  exact rEmb_R k j

lemma conjTranspose_rEmb (k : Fin n) (Z : Matrix (Big d s r) (Big d s r) ℂ) :
    (rEmb k Z)ᴴ = rEmb k Zᴴ := conjTranspose_embA _ _

/-- The channel of register `k` on `1 ⊗ Y` is `1 ⊗ 𝒯_I Y`. -/
lemma chan_reg (k : Fin n) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (Vb k).ptr ((Urow k)ᴴ * siteHom (Reg d s n) (Cfg d r) Y * Urow k)
      = siteHom (Reg d s n) (Cfg d r) (Tc (s := s) univ Y) := by
  rw [← rEmb_UG, conjTranspose_rEmb, ← rEmb_site (s := s) k Y, ← map_mul, ← map_mul,
    Vb_ptr_rEmb]
  rfl

lemma Urow_unitary (k : Fin n) :
    (Urow (d := d) (s := s) (r := r) k)ᴴ * Urow k = 1 ∧ Urow (d := d) (s := s) (r := r) k * (Urow k)ᴴ = 1 := by
  have h : (Urow (d := d) (s := s) (r := r) k)ᴴ * Urow k = 1 := by
    rw [← rEmb_UG, conjTranspose_rEmb, ← map_mul, UG, (Fc d s r).Ul_unitary, map_one]
  exact ⟨h, mul_eq_one_comm.mp h⟩

lemma Urow_comm {i k : Fin n} (hik : i ≠ k) : (Vb (d := d) (s := s) (r := r) i).Comm (Urow k) := by
  rw [← rEmb_UG]; exact rEmb_comm hik _

lemma comm_conjTranspose_of {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {V : MU (Matrix m m ℂ) ι} (hV : V.Star)
    (h : V.Comm A) : V.Comm Aᴴ := by
  intro a b
  have := congrArg conjTranspose (h b a)
  rw [conjTranspose_mul, conjTranspose_mul, hV] at this
  exact this.symm

/-- Conjugation by a unitary commuting with `V` commutes with `V.ptr`. -/
lemma ptr_conj_comm {m : Type*} [Fintype m] [DecidableEq m] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V : MU (Matrix m m ℂ) ι} (hV : V.Star) {A : Matrix m m ℂ} (h : V.Comm A)
    (X : Matrix m m ℂ) : V.ptr (Aᴴ * X * A) = Aᴴ * V.ptr X * A := by
  rw [V.ptr_mul_right h, V.ptr_mul_left (comm_conjTranspose_of hV h)]

/-- `G_{l_0} ∘ G_{l_1} ∘ ⋯`, `G_k Z = U^{(k)*} Z U^{(k)}`. -/
def GLs : List (Fin n) → MR d s n r → MR d s n r
  | [], Z => Z
  | k :: l, Z => (Urow (d := d) (s := s) k)ᴴ * GLs l Z * Urow k

lemma GL_eq (l : List (Fin n)) (Z : MR d s n r) :
    GLs (d := d) (s := s) l Z
      = ((l.reverse.map (Urow (d := d) (s := s) (r := r))).prod)ᴴ * Z
        * (l.reverse.map (Urow (d := d) (s := s) (r := r))).prod := by
  induction l with
  | nil => simp [GLs]
  | cons k l ih =>
    rw [GLs, ih, List.reverse_cons, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      conjTranspose_mul, Matrix.mul_assoc]

lemma GL_comm (l : List (Fin n)) {i : Fin n} (hi : i ∉ l) {Z : MR d s n r}
    (hZ : (Vb (d := d) (s := s) i).Comm Z) : (Vb i).Comm (GLs (d := d) (s := s) l Z) := by
  induction l with
  | nil => exact hZ
  | cons k l ih =>
    have hik : i ≠ k := fun e => hi (e ▸ List.mem_cons_self)
    have hl : i ∉ l := fun h => hi (List.mem_cons_of_mem _ h)
    exact MU.comm_mul _ (MU.comm_mul _ (comm_conjTranspose_of (Vb_Star i) (Urow_comm hik))
      (ih hl)) (Urow_comm hik)

/-- The iterated channel against any `W` acting trivially on the registers of `l`. -/
lemma trace_iter (l : List (Fin n)) (hl : l.Nodup) (W : MR d s n r)
    (hW : ∀ k ∈ l, (Vb (d := d) (s := s) k).Comm W) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    trace (W * siteHom (Reg d s n) (Cfg d r) ((Tc (s := s) univ)^[l.length] Y))
      = trace (W * GLs (d := d) (s := s) l (siteHom (Reg d s n) (Cfg d r) Y)) := by
  induction l generalizing W with
  | nil => rfl
  | cons k l ih =>
    rw [List.nodup_cons] at hl
    rw [List.length_cons, Function.iterate_succ_apply', ← chan_reg k,
      ← (Vb k).ptr_mul_left (hW k List.mem_cons_self), (Vb k).trace_ptr, GLs]
    have hW' : ∀ k' ∈ l, (Vb (d := d) (s := s) k').Comm (Urow k * W * (Urow k)ᴴ) := by
      intro k' hk'
      have hkk : k' ≠ k := fun e => hl.1 (e ▸ hk')
      exact MU.comm_mul _ (MU.comm_mul _ (Urow_comm hkk) (hW k' (List.mem_cons_of_mem _ hk')))
        (comm_conjTranspose_of (Vb_Star k') (Urow_comm hkk))
    have e1 : trace (W * ((Urow k)ᴴ * siteHom (Reg d s n) (Cfg d r)
          ((Tc (s := s) univ)^[l.length] Y) * Urow k))
        = trace (Urow k * W * (Urow k)ᴴ * siteHom (Reg d s n) (Cfg d r)
          ((Tc (s := s) univ)^[l.length] Y)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have e2 : trace (W * ((Urow k)ᴴ * GLs (d := d) (s := s) l (siteHom (Reg d s n) (Cfg d r) Y)
          * Urow k))
        = trace (Urow k * W * (Urow k)ᴴ * GLs (d := d) (s := s) l
          (siteHom (Reg d s n) (Cfg d r) Y)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e1, ih hl.2 _ hW', ← e2]

/-- Rows to columns: `U^{(n-1)} ⋯ U^{(0)} = 𝐕_{r-1} ⋯ 𝐕_0`. -/
lemma rows_eq_cols :
    (((List.finRange n).reverse).map (Urow (d := d) (s := s) (r := r))).prod = Ubig d s n r := by
  unfold Ubig Urow Vj
  exact (grid_prod (fun k j => Rb (d := d) (s := s) k j) _ _
    (List.nodup_reverse.mpr (List.nodup_finRange r)) (List.nodup_reverse.mpr (List.nodup_finRange n))
    (fun a a' b b' haa hbb => Rb_comm haa hbb)).symm

lemma Ubig_unitary : (Ubig d s n r)ᴴ * Ubig d s n r = 1 := by
  rw [← rows_eq_cols]
  generalize ((List.finRange n).reverse) = l
  induction l with
  | nil => simp
  | cons k l ih =>
    rw [List.map_cons, List.prod_cons, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (Urow k), (Urow_unitary k).1, Matrix.one_mul, ih]

lemma trace_siteHom_mul (O Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    trace ((siteHom (Reg d s n) (Cfg d r) O)ᴴ * siteHom (Reg d s n) (Cfg d r) Y)
      = (Fintype.card (Reg d s n) : ℂ) * trace (Oᴴ * Y) := by
  rw [conjTranspose_siteHom, ← map_mul, siteHom_apply, trace_kronecker, trace_one]

/-- **lem:row-powers**, finite volume, in pairing form:
`|Reg| Tr(O^* 𝒯_I^n Y) = Tr((1⊗O)^* 𝐔^* (1⊗Y) 𝐔)` with `𝐔 = 𝐕_{r-1} ⋯ 𝐕_0`,
`𝐕_j = R^{(n-1)}_j ⋯ R^{(0)}_j`. -/
theorem row_powers (O Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (Fintype.card (Reg d s n) : ℂ) * trace (Oᴴ * (Tc (s := s) univ)^[n] Y)
      = trace ((siteHom (Reg d s n) (Cfg d r) O)ᴴ * (Ubig d s n r)ᴴ
          * siteHom (Reg d s n) (Cfg d r) Y * Ubig d s n r) := by
  have hW : ∀ k ∈ List.finRange n,
      (Vb (d := d) (s := s) k).Comm ((siteHom (Reg d s n) (Cfg d r) O)ᴴ) := by
    intro k _ a b
    rw [conjTranspose_siteHom, Vb_E]
    exact (aux_site_comm _ _).symm
  have h := trace_iter (List.finRange n) (List.nodup_finRange n) _ hW Y
  simp only [List.length_finRange] at h
  rw [← trace_siteHom_mul, h, GL_eq, rows_eq_cols]
  simp only [Matrix.mul_assoc]

end Kpz.Rows.Finite
