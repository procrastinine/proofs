import Kpz.CurrentBound.Peel

/-!
# lem:column: the unitary-colligation representation of the coefficients

On `R + 1` + `m + 1` sites (Lean sites `0, …, R` carry `O`, site `R` is the manuscript's site `0`;
the bond `{R + m, R + m + 1}` is the manuscript's `{m, m+1}`):

`Tr((1 ⊗ (O ⊗ 1))^* 𝐔^* (1 ⊗ X) 𝐔) = d^{m+1} Λ_O(C A^m v)`   (`pairing_eq`)

for `X = Σ_t x'_t ⊗ x''_t` at the bond, where, on `End(𝐀 ⊗ ℂ^d)` (`Mt d s n`),
`Φ Z = 𝐕^* Z 𝐕` (`Phi1`), `A = τ_site ∘ Φ` (`Aop`), `C = (1 - τ_site) ∘ Φ` (`Cop`),
`v = Σ_t τ_site(𝐕^*(1⊗x''_t)𝐕) ⊗ x'_t` (`vOf`), and
`Λ_O(Z) = Tr((1⊗O)^* 𝐔_{<R}^* (Z at site R) 𝐔_{<R})` (`LamO`) depends only on `O`.
In the manuscript's notation `A^m v = A^{m-1}(Bv)`, `B = τ_site ∘ Φ` on `ℰ ⊗ 𝒫'`.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker

namespace Kpz.CurrentBound

open Kpz.Rows.Finite

open Kpz.Lax

variable {d s n : ℕ} [NeZero d]

/-- `A Z = τ_site(𝐕^* Z 𝐕)` (as an element of `End(𝐀) ⊗ 1`). -/
def Aop (Z : Mt d s n) : Mt d s n := (Us (d := d) (s := s) (n := n)).ptr (Phi1 Z)

/-- `C Z = (1 - τ_site)(𝐕^* Z 𝐕)`. -/
def Cop (Z : Mt d s n) : Mt d s n := Phi1 Z - (Us (d := d) (s := s) (n := n)).ptr (Phi1 Z)

/-- `v = Σ_t τ_site(𝐕^*(1 ⊗ x''_t)𝐕) ⊗ x'_t`. -/
def vOf {T : Type*} [Fintype T] (x' x'' : T → Matrix (Fin d) (Fin d) ℂ) : Mt d s n :=
  ∑ t, auxHom (Reg d s n) (Fin d) (PhiF (x'' t)) * siteHom (Reg d s n) (Fin d) (x' t)

/-- `Λ_O(Z) = Tr((1⊗O)^* 𝐔_{<R}^* (Z at site R) 𝐔_{<R})` on `R + 1` sites. -/
def LamO {R : ℕ} (O : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ) (Z : Mt d s n) : ℂ :=
  trace ((siteHom (Reg d s n) (Cfg d (R + 1)) O)ᴴ * (Uk (d := d) (s := s) (n := n) (r := R + 1) R)ᴴ
    * sEmb (Fin.last R) Z * Uk R)

lemma auxHom_Aflat_iter (i : ℕ) (M : Matrix (Reg d s n) (Reg d s n) ℂ) :
    auxHom (Reg d s n) (Fin d) (Aflat^[i] M) = Aop^[i] (auxHom (Reg d s n) (Fin d) M) := by
  induction i generalizing M with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    congr 1
    rw [Aop, Us_ptr]; rfl

lemma Ub_ptr_siteHom {r : ℕ} (k : Fin r) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (Ub (s := s) (n := n) k).ptr (siteHom (Reg d s n) (Cfg d r) Y)
      = siteHom (Reg d s n) (Cfg d r) ((siteMU k).ptr Y) := by
  rw [← MU.ptr_map]
  exact MU.ptr_congr (fun a b => rfl) _

lemma Ub_comm_siteHom {r : ℕ} (k : Fin r) {Y : Matrix (Cfg d r) (Cfg d r) ℂ}
    (hY : (siteMU k).Comm Y) : (Ub (s := s) (n := n) k).Comm (siteHom (Reg d s n) (Cfg d r) Y) := by
  intro a b
  rw [Ub_E, ← map_mul, ← map_mul, ← siteMU_E, hY a b]

lemma Ub_comm_siteHom_loc {r : ℕ} {k j : Fin r} (hkj : k ≠ j) (o : Matrix (Fin d) (Fin d) ℂ) :
    (Ub (s := s) (n := n) k).Comm (siteHom (Reg d s n) (Cfg d r) (loc j o)) :=
  Ub_comm_siteHom k (comm_loc_of_ne (Ne.symm hkj) o)

lemma conjTranspose_xEmb {R k : ℕ} (Z : MR d s n R) :
    (xEmb (k := k) Z)ᴴ = xEmb Zᴴ := conjTranspose_embA _ _

lemma xEmb_Uk {R k : ℕ} : ∀ l, l ≤ R →
    xEmb (k := k) (Uk (d := d) (s := s) (n := n) (r := R) l) = Uk (r := R + k) l := by
  intro l hl
  induction l with
  | zero => simp [Uk]
  | succ l ih =>
    rw [Uk_succ l (by omega), Uk_succ l (by omega), map_mul, ih (by omega), xEmb_Vj]
    rfl

lemma trace_ext_pairing {R k : ℕ} (W₀ : MR d s n (R + 1)) (S : Mt d s n) :
    trace (xEmb (k := k) W₀ * (Uk (d := d) (s := s) (n := n) (r := R + 1 + k) R)ᴴ
        * sEmb (Fin.castAdd k (Fin.last R)) S * Uk R)
      = (d : ℂ) ^ k * trace (W₀ * (Uk (d := d) (s := s) (n := n) (r := R + 1) R)ᴴ
        * sEmb (Fin.last R) S * Uk R) := by
  rw [← xEmb_sEmb, ← xEmb_Uk (R := R + 1) (k := k) R (by omega), conjTranspose_xEmb, ← map_mul,
    ← map_mul, ← map_mul, trace_xEmb]

/-- **The colligation representation** (proof of lem:column). -/
theorem pairing_eq (R m : ℕ) (hm : 1 ≤ m) (O : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ)
    (hO : (siteMU (Fin.last R)).ptr O = 0) {T : Type*} [Fintype T]
    (x' x'' : T → Matrix (Fin d) (Fin d) ℂ) :
    trace ((siteHom (Reg d s n) (Cfg d (R + 1 + (m + 1))) (padR (m + 1) O))ᴴ
        * (Ubig d s n (R + 1 + (m + 1)))ᴴ
        * siteHom (Reg d s n) (Cfg d (R + 1 + (m + 1)))
            (∑ t, loc (⟨R + m, by omega⟩ : Fin (R + 1 + (m + 1))) (x' t)
              * loc (⟨R + m + 1, by omega⟩ : Fin (R + 1 + (m + 1))) (x'' t))
        * Ubig d s n (R + 1 + (m + 1)))
      = (d : ℂ) ^ (m + 1) * LamO O (Cop (Aop^[m] (vOf (s := s) (n := n) x' x''))) := by
  set r := R + 1 + (m + 1) with hr
  set y : Fin r := ⟨R + m, by omega⟩ with hy
  set y' : Fin r := ⟨R + m + 1, by omega⟩ with hy'
  have hyy : y ≠ y' := fun e => by have := congrArg Fin.val e; simp [hy, hy'] at this
  set W := (siteHom (Reg d s n) (Cfg d r) (padR (m + 1) O))ᴴ with hWdef
  -- commutation of `W` with the sites right of `O`
  have hWc : ∀ l (hl : l < r), R + 1 ≤ l → (Ub (s := s) (n := n) ⟨l, hl⟩).Comm W := by
    intro l hl hRl
    have e : (⟨l, hl⟩ : Fin r) = Fin.natAdd (R + 1) (⟨l - (R + 1), by omega⟩ : Fin (m + 1)) := by
      ext; simp; omega
    rw [hWdef, e]
    exact comm_conjTranspose_of (Ub_Star _) (Ub_comm_siteHom _ (padR_comm _ O))
  have hWp : (Ub (s := s) (n := n) (⟨R, by omega⟩ : Fin r)).ptr W = 0 := by
    have e : (⟨R, by omega⟩ : Fin r) = Fin.castAdd (m + 1) (Fin.last R) := by ext; simp
    rw [hWdef, ← MU.ptr_conjTranspose _ (Ub_Star _), e, Ub_ptr_siteHom, padR_ptr, hO, map_zero,
      map_zero, conjTranspose_zero]
  -- step 1: the bond
  have hX : siteHom (Reg d s n) (Cfg d r) (∑ t, loc y (x' t) * loc y' (x'' t))
      = ∑ t, sEmb y' (siteHom (Reg d s n) (Fin d) (x'' t))
          * siteHom (Reg d s n) (Cfg d r) (loc y (x' t)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [loc_comm hyy, map_mul, sEmb_site]
  have hstep1 : ∀ t, trace (W * (Uk (d := d) (s := s) (n := n) (r := r) (R + m + 2))ᴴ
        * (sEmb y' (siteHom (Reg d s n) (Fin d) (x'' t))
          * siteHom (Reg d s n) (Cfg d r) (loc y (x' t))) * Uk (R + m + 2))
      = trace (W * (Uk (d := d) (s := s) (n := n) (r := r) (R + m + 1))ᴴ
        * sEmb y (auxHom (Reg d s n) (Fin d) (PhiF (x'' t)) * siteHom (Reg d s n) (Fin d) (x' t))
        * Uk (R + m + 1)) := by
    intro t
    have hH2 : Commute (siteHom (Reg d s n) (Cfg d r) (loc y (x' t))) (Vj (s := s) y') := by
      have e : siteHom (Reg d s n) (Cfg d r) (loc y (x' t))
          = ∑ a, ∑ b, x' t a b • (Ub (s := s) (n := n) y).E a b := by
        rw [loc_eq_sum, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_smul]; rfl
      rw [e]
      exact comm_sum_E _ (Ub_comm_Vj hyy) _
    have h := peel_one (R + m + 1) (by omega) W (hWc _ _ (by omega))
      (siteHom (Reg d s n) (Fin d) (x'' t)) (siteHom (Reg d s n) (Cfg d r) (loc y (x' t)))
      (Ub_comm_siteHom_loc (Ne.symm hyy) _) hH2
    rw [h, Us_ptr, sEmb_aux, map_mul, sEmb_aux, sEmb_site]
    rfl
  have hUr : Ubig d s n r = Uk (d := d) (s := s) (n := n) (r := r) (R + m + 2) := by
    rw [Ubig_eq_Uk, show r = R + m + 2 by omega]
  rw [hX, hUr, Matrix.mul_sum, Matrix.sum_mul, trace_sum]
  simp_rw [hstep1]
  rw [← trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, ← map_sum]
  -- step 2: the site `y`
  have h2 := peel_one (R + m) (by omega) W (hWc _ _ (by omega)) (vOf (s := s) (n := n) x' x'') 1
    (fun a b => by simp) (Commute.one_left _)
  rw [Matrix.mul_one, Matrix.mul_one] at h2
  rw [show R + m + 1 = R + m + 1 from rfl]
  change trace (W * (Uk (R + m + 1))ᴴ * sEmb y (vOf x' x'') * Uk (R + m + 1)) = _
  rw [h2, Us_ptr, sEmb_aux]
  -- step 3: the empty sites
  have h3 := peel_mid (d := d) (s := s) (n := n) (r := r) (R + 1) W
    (ptrS (Phi1 (vOf (s := s) (n := n) x' x''))) (m - 1) (by omega)
    (fun l hl h1 _ => hWc l hl h1)
  rw [show R + 1 + (m - 1) = R + m by omega] at h3
  rw [h3]
  -- step 4: the site `R` (the manuscript's site 0)
  have e4 : auxHom (Reg d s n) (Cfg d r)
        (Aflat^[m - 1] (ptrS (Phi1 (vOf (s := s) (n := n) x' x''))))
      = sEmb (⟨R, by omega⟩ : Fin r) (Aop^[m] (vOf (s := s) (n := n) x' x'')) := by
    rw [← sEmb_aux (⟨R, by omega⟩ : Fin r), auxHom_Aflat_iter, ← Us_ptr]
    congr 1
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, Function.iterate_succ_apply]
    rfl
  rw [e4, peel_last R (by omega) W hWp]
  -- step 5: back to `R + 1` sites
  have e5 : (⟨R, by omega⟩ : Fin r) = Fin.castAdd (m + 1) (Fin.last R) := by ext; simp
  have eW : W = xEmb (k := m + 1) ((siteHom (Reg d s n) (Cfg d (R + 1)) O)ᴴ) := by
    rw [hWdef, ← conjTranspose_xEmb, xEmb_site]
  rw [e5, eW, trace_ext_pairing]
  rfl

end Kpz.CurrentBound
