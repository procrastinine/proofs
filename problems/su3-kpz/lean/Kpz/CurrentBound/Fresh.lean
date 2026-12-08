import Kpz.CurrentBound.Concrete
import Kpz.CurrentBound.SiteTrace
import Kpz.Lax.Moments

/-!
# lem:fresh: fresh registers

`𝐀 = Aux_s^{⊗n}` has basis `Reg d s n = Fin n → SymIdx d s`; operators on `𝐀 ⊗ ℂ^d` are
matrices over `BigF d s n = Reg d s n × Fin d`. Register `k` carries the `Sym^s` generators
`Lr k` (= `symRep` at factor `k`), the site carries the units `Us`, and the gate of register `k`
is `Rr k = R^{(k)}(0)`. With `𝐕 = R^{(n)} ⋯ R^{(1)}` (`Rr (n-1) ⋯ Rr 0`) and
`Φ(Y) = τ_site(𝐕^*(1⊗Y)𝐕) ∈ End(𝐀)`, `Ψ(Y) = τ_site(𝐕(1⊗Y)𝐕^*)`:

* `fresh` — `⟨Φ Y, Φ Y'⟩ = α_n ⟨Y, Y'⟩` for traceless `Y, Y'` (normalized Hilbert–Schmidt
  products on `End(𝐀)` and `M_d(ℂ)`), `α_n = 1 - (1-p_s)^n`, `p_s = γ_s/W_0²`;
* `fresh'` — the same for `Ψ`.

The proof follows the manuscript: one register at a time, the identity-site-letter part of the
conjugated traceless part has squared norm `p_s` times that of the traceless part
(`key_step`, from lem:onesite(iii),(iv)), and the rest is unitarity and Pythagoras.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset

namespace Kpz.CurrentBound

open Kpz.Lax

/-! ### Generic facts on matrix units -/

/-- `loc j` as an algebra homomorphism. -/
def locAlg {d r : ℕ} (j : Fin r) : Matrix (Fin d) (Fin d) ℂ →ₐ[ℂ] Matrix (Cfg d r) (Cfg d r) ℂ where
  toFun := loc j
  map_one' := loc_one j
  map_mul' o o' := (loc_mul_loc j o o').symm
  map_zero' := loc_zero j
  map_add' := loc_add j
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, loc_smul, loc_one]

end Kpz.CurrentBound

namespace Kpz.Lax

namespace MU

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : Type*} [Fintype n] [DecidableEq n]
variable (U : MU A n)

lemma ptr_map {B : Type*} [Ring B] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (x : A) :
    (U.map f).ptr (f x) = f (U.ptr x) := by
  unfold MU.ptr; simp only [MU.map_E, map_smul, map_sum, map_mul]

/-- The block entries `h_ab = Σ_x E_xa h E_bx` (in the commutant of `U`). -/
def entr (h : A) (a b : n) : A := ∑ x, U.E x a * h * U.E b x

lemma commF_entr (h : A) : U.CommF (U.entr h) := by
  intro a b c e
  unfold entr
  rw [Finset.sum_mul, Finset.mul_sum]
  have h1 : ∀ x, U.E x a * h * U.E b x * U.E c e = if x = c then U.E c a * h * U.E b e else 0 := by
    intro x; rw [mul_assoc, U.mul_E]; split_ifs with hx <;> simp [hx]
  have h2 : ∀ x, U.E c e * (U.E x a * h * U.E b x) = if e = x then U.E c a * h * U.E b x else 0 := by
    intro x; rw [← mul_assoc, ← mul_assoc, U.mul_E]; split_ifs <;> simp [mul_assoc]
  simp_rw [h1, h2]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq]
  simp

lemma blk_entr (h : A) : U.blk (U.entr h) = h := by
  unfold blk entr
  have e1 : ∀ a b, (∑ x, U.E x a * h * U.E b x) * U.E a b = U.E a a * h * U.E b b := by
    intro a b
    rw [Finset.sum_mul]
    have : ∀ x, U.E x a * h * U.E b x * U.E a b = if x = a then U.E a a * h * U.E b b else 0 := by
      intro x; rw [mul_assoc, U.mul_E]; split_ifs with hx <;> simp [hx]
    simp_rw [this]; simp
  simp_rw [e1]
  rw [← Finset.sum_mul_sum]
  simp_rw [← Finset.sum_mul, U.sum_E, one_mul, mul_one]

lemma sum_entr_diag [Nonempty n] (h : A) : ∑ a, U.entr h a a = (Fintype.card n : ℂ) • U.ptr h := by
  unfold entr ptr
  rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul,
    Finset.sum_comm]

lemma comm_entr {m : Type*} [Fintype m] [DecidableEq m] {V : MU A m} (hVU : V.Commutes U)
    {h : A} (hh : V.Comm h) (a b : n) : V.Comm (U.entr h a b) := by
  unfold entr
  refine V.comm_sum _ fun x _ => V.comm_mul (V.comm_mul ?_ hh) ?_
  · intro c e; exact (hVU c e x a).symm
  · intro c e; exact (hVU c e b x).symm

end MU

end Kpz.Lax

namespace Kpz.CurrentBound

open Kpz.Lax

/-! ### The register model -/

section Model

variable (d s n : ℕ)

/-- `dim Sym^s`. -/
abbrev mA : ℕ := Module.finrank ℂ (symSub d s)

/-- Basis of `𝐀 = Aux_s^{⊗n}`. -/
abbrev Reg : Type := Cfg (mA d s) n

/-- Basis of `𝐀 ⊗ ℂ^d`. -/
abbrev BigF : Type := Reg d s n × Fin d

end Model

variable {d s n : ℕ} [NeZero d]

instance : NeZero (mA d s) :=
  ⟨Nat.pos_iff_ne_zero.mp (Fin.pos_iff_nonempty.mpr (inferInstance : Nonempty (SymIdx d s)))⟩

/-- Operators of register `k`. -/
def regHom (k : Fin n) :
    Matrix (SymIdx d s) (SymIdx d s) ℂ →ₐ[ℂ] Matrix (BigF d s n) (BigF d s n) ℂ :=
  (auxHom (Reg d s n) (Fin d)).comp (locAlg (d := mA d s) k)

/-- The generators `G_ab` at register `k`. -/
def Lr (k : Fin n) : GlRel (Matrix (BigF d s n) (BigF d s n) ℂ) d s := (symRep d s).map (regHom k)

/-- The site units. -/
def Us : MU (Matrix (BigF d s n) (BigF d s n) ℂ) (Fin d) :=
  (stdMU (Fin d)).map (siteHom (Reg d s n) (Fin d))

/-- The units of register `k`. -/
def Vr (k : Fin n) : MU (Matrix (BigF d s n) (BigF d s n) ℂ) (SymIdx d s) :=
  (siteMU (d := mA d s) k).map (auxHom (Reg d s n) (Fin d))

/-- The gate of register `k`: `R^{(k)}(0)`. -/
def Rr (k : Fin n) : Matrix (BigF d s n) (BigF d s n) ℂ := Rop (Lr k) Us 0

lemma Us_E (a b : Fin d) :
    (Us (d := d) (s := s) (n := n)).E a b = siteHom (Reg d s n) (Fin d) (Matrix.single a b 1) :=
  rfl

lemma Vr_E (k : Fin n) (x y : SymIdx d s) :
    (Vr k).E x y = auxHom (Reg d s n) (Fin d) (loc k (eu (d := mA d s) x y)) := rfl

lemma Lr_g (k : Fin n) (a b : Fin d) :
    (Lr (s := s) k).g a b = auxHom (Reg d s n) (Fin d) (loc k ((symRep d s).g a b)) := rfl

lemma regHom_apply (k : Fin n) (X : Matrix (SymIdx d s) (SymIdx d s) ℂ) :
    regHom (d := d) (s := s) k X = auxHom (Reg d s n) (Fin d) (loc k X) := rfl

lemma Lr_star (k : Fin n) : StarG (Lr (d := d) (s := s) k) := by
  intro a b
  rw [Lr_g, Lr_g, star_auxHom, conjTranspose_loc, symRep_star]

lemma Us_star : StarU (Us (d := d) (s := s) (n := n)) := by
  intro a b
  rw [Us_E, Us_E, star_siteHom, conjTranspose_single_one]

lemma Us_Star : (Us (d := d) (s := s) (n := n)).Star := fun a b => Us_star a b

lemma Lr_comm (k : Fin n) : CommU (Lr (d := d) (s := s) k) Us := by
  intro a b x y
  rw [Lr_g, Us_E]; exact aux_site_comm _ _

lemma Vr_Us (k : Fin n) : (Vr (d := d) (s := s) k).Commutes Us := by
  intro a b c e
  rw [Vr_E, Us_E]; exact aux_site_comm _ _

lemma Vr_star (k : Fin n) : StarU (Vr (d := d) (s := s) k) := by
  intro x y
  rw [Vr_E, Vr_E, star_auxHom, conjTranspose_loc, conjTranspose_eu]

lemma Lr_eq_sum (k : Fin n) (a b : Fin d) :
    (Lr (s := s) k).g a b = ∑ x, ∑ y, ((symRep d s).g a b) x y • (Vr (d := d) (s := s) k).E x y := by
  rw [Lr_g, loc_eq_sum]
  simp only [map_sum, map_smul, Vr_E, siteMU_E]

lemma Vr_comm_Lr {k k' : Fin n} (h : k ≠ k') (a b : Fin d) :
    (Vr (d := d) (s := s) k).Comm ((Lr k').g a b) := by
  intro x y
  rw [Lr_g, Vr_E, ← map_mul, ← map_mul, loc_comm (Ne.symm h)]

lemma Vr_comm_Us (k : Fin n) (a b : Fin d) : (Vr (d := d) (s := s) k).Comm (Us.E a b) :=
  fun x y => (Vr_Us k x y a b).symm

lemma Us_comm_Vr (k : Fin n) (x y : SymIdx d s) : (Us (d := d) (s := s) (n := n)).Comm ((Vr k).E x y) :=
  fun a b => Vr_Us k x y a b

lemma comm_Lr_of {k : Fin n} {x : Matrix (BigF d s n) (BigF d s n) ℂ} (hx : (Vr k).Comm x)
    (a b : Fin d) : Commute x ((Lr k).g a b) := by
  rw [Lr_eq_sum]
  refine Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
  exact (Commute.smul_right (hx i j) _)

/-- Anything acting trivially on the site and on register `k` commutes with `R^{(k)}`. -/
lemma comm_Rr {k : Fin n} {x : Matrix (BigF d s n) (BigF d s n) ℂ} (hU : Us.Comm x)
    (hV : (Vr k).Comm x) : Commute x (Rr k) := by
  have hg := comm_Lr_of hV
  have hE : ∀ a b, Commute x (Us.E a b) := fun a b => hU a b
  unfold Rr Rop Zop Xop MU.blk
  refine Commute.smul_right (Commute.add_right ((Commute.one_right x).smul_right _)
    (Commute.smul_right (Commute.sub_right ?_ ((Commute.one_right x).smul_right _)) _)) _
  exact Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
    (hg b a).mul_right (hE a b)

lemma Rr_unitary (k : Fin n) :
    (Rr (d := d) (s := s) k)ᴴ * Rr k = 1 ∧ Rr (d := d) (s := s) k * (Rr k)ᴴ = 1 :=
  ⟨star_R_mul_R (Lr_star k) Us_star (Lr_comm k) 0, R_mul_star_R (Lr_star k) Us_star (Lr_comm k) 0⟩

lemma comm_star_of {x T : Matrix (BigF d s n) (BigF d s n) ℂ} (hT : Tᴴ * T = 1 ∧ T * Tᴴ = 1)
    (h : Commute x T) : Commute x Tᴴ := by
  have hxT := h.eq
  show x * Tᴴ = Tᴴ * x
  calc x * Tᴴ = Tᴴ * T * x * Tᴴ := by rw [hT.1, Matrix.one_mul]
    _ = Tᴴ * (T * x) * Tᴴ := by simp only [Matrix.mul_assoc]
    _ = Tᴴ * (x * T) * Tᴴ := by rw [hxT]
    _ = Tᴴ * x * (T * Tᴴ) := by simp only [Matrix.mul_assoc]
    _ = Tᴴ * x := by rw [hT.2, Matrix.mul_one]

lemma Vr_comm_Rr {j k : Fin n} (h : j ≠ k) : (Vr (d := d) (s := s) j).Comm (Rr k) := by
  intro x y
  have hU : Us.Comm ((Vr (d := d) (s := s) j).E x y) := Us_comm_Vr j x y
  have hV : (Vr k).Comm ((Vr (d := d) (s := s) j).E x y) := by
    intro x' y'
    rw [Vr_E, Vr_E, ← map_mul, ← map_mul, loc_comm h]
  exact (comm_Rr hU hV).eq.symm

/-! ### The site partial trace and block traces -/

section PtrS

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The normalized partial trace `τ_site` over the second (site) factor. -/
def ptrS (M : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  fun i i' => (Fintype.card β : ℂ)⁻¹ * ∑ c, M (i, c) (i', c)

lemma kron_single_mul_mul (a b : β) (M : Matrix (α × β) (α × β) ℂ) (i i' : α) (c c' : β) :
    (siteHom α β (Matrix.single a b 1) * M * siteHom α β (Matrix.single b a 1)) (i, c) (i', c')
      = if a = c ∧ a = c' then M (i, b) (i', b) else 0 := by
  simp only [siteHom_apply, Matrix.mul_apply, kronecker_apply, Fintype.sum_prod_type,
    Matrix.single, of_apply, Matrix.one_apply]
  by_cases h1 : a = c <;> by_cases h2 : a = c' <;>
    simp [h1, h2, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite, ite_mul]

lemma siteU_ptr (M : Matrix (α × β) (α × β) ℂ) :
    ((stdMU β).map (siteHom α β)).ptr M = auxHom α β (ptrS M) := by
  ext ⟨i, c⟩ ⟨i', c'⟩
  simp only [MU.ptr, MU.map_E, stdMU_E, Matrix.smul_apply, Matrix.sum_apply, kron_single_mul_mul,
    auxHom_apply, kronecker_apply, Matrix.one_apply, ptrS, smul_eq_mul]
  by_cases h : c = c'
  · subst h
    simp only [and_self, if_true, mul_one]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · simp only [if_neg h, mul_zero]
    rw [Finset.sum_eq_zero]
    · simp
    · intro a _
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact h (h1.symm.trans h2)

lemma trace_auxHom (M : Matrix α α ℂ) :
    trace (auxHom α β M) = (Fintype.card β : ℂ) * trace M := by
  rw [auxHom_apply, trace_kronecker, trace_one, mul_comm]

lemma trace_siteHom (Y : Matrix β β ℂ) :
    trace (siteHom α β Y) = (Fintype.card α : ℂ) * trace Y := by
  rw [siteHom_apply, trace_kronecker, trace_one]

end PtrS

/-- Polarized form of `trace_blk`. -/
lemma trace_blk2 {m : Type*} [Fintype m] [DecidableEq m] (U : MU (Matrix m m ℂ) (Fin d))
    (hU : U.Star) {F F' : Fin d → Fin d → Matrix m m ℂ} (hF : U.CommF F) (hF' : U.CommF F') :
    trace ((U.blk F)ᴴ * U.blk F') = ((d : ℂ))⁻¹ * ∑ x, ∑ y, trace ((F x y)ᴴ * F' x y) := by
  have hFs : ∀ x y, U.Comm (F x y)ᴴ := by
    intro x y a b
    have := congrArg conjTranspose (hF x y b a)
    rw [conjTranspose_mul, conjTranspose_mul, hU] at this
    exact this.symm
  have h2 : ∀ x y z w, trace ((F x y * U.E x y)ᴴ * (F' z w * U.E z w))
      = if w = y then (if z = x then ((d : ℂ))⁻¹ * trace ((F x y)ᴴ * F' x y) else 0) else 0 := by
    intro x y z w
    rw [conjTranspose_mul, hU]
    have e : U.E y x * (F x y)ᴴ * (F' z w * U.E z w)
        = U.E y x * (((F x y)ᴴ * F' z w) * U.E z w) := by simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm, Matrix.mul_assoc, U.mul_E]
    by_cases hwy : w = y
    · rw [if_pos hwy, U.trace_mul_E (U.comm_mul (hFs x y) (hF' z w)), Fintype.card_fin]
      subst hwy
      by_cases hzx : z = x
      · subst hzx; simp
      · simp [hzx]
    · rw [if_neg hwy, Matrix.mul_zero, trace_zero]; simp [hwy]
  unfold MU.blk
  simp_rw [conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, trace_sum, h2]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]

/-- Pythagoras for the partial trace. -/
lemma trace_sub_ptr {m : Type*} [Fintype m] [DecidableEq m] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (U : MU (Matrix m m ℂ) ι) (hU : U.Star) (x y : Matrix m m ℂ) :
    trace ((x - U.ptr x)ᴴ * (y - U.ptr y)) = trace (xᴴ * y) - trace ((U.ptr x)ᴴ * U.ptr y) := by
  have h1 : trace (xᴴ * U.ptr y) = trace ((U.ptr x)ᴴ * y) := U.trace_conjTranspose_ptr hU x y
  have h2 : trace ((U.ptr x)ᴴ * U.ptr y) = trace ((U.ptr x)ᴴ * y) := by
    rw [U.trace_conjTranspose_ptr hU, U.ptr_ptr]
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub,
    trace_sub, h1, h2]
  ring

/-! ### One fresh register -/

/-- `e_ab - δ_ab/d` (traceless). -/
def Yt (a b : Fin d) : Matrix (Fin d) (Fin d) ℂ := eu a b - (if a = b then ((d : ℂ))⁻¹ else 0) • 1

lemma trace_Yt (a b : Fin d) : trace (Yt a b) = 0 := by
  unfold Yt eu
  rw [trace_sub, trace_smul, trace_one, Fintype.card_fin]
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  by_cases h : a = b
  · subst h; simp [Matrix.trace, Matrix.single, hd]
  · rw [if_neg h, zero_smul, sub_zero]
    unfold Matrix.trace
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Matrix.diag, Matrix.single, of_apply]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact h (h1.trans h2.symm)

lemma Q_Yt {A : Type*} [Ring A] [Algebra ℂ A] (L : GlRel A d s) (a b : Fin d) :
    L.Q (Yt a b) = L.g a b - ((if a = b then ((d : ℂ))⁻¹ else 0) * s) • (1 : A) := by
  have h1 : L.Q (eu a b) = L.g a b := by
    unfold GlRel.Q eu
    simp [Matrix.single, ite_smul, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  have h2 : L.Q 1 = (s : ℂ) • (1 : A) := by
    unfold GlRel.Q
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    exact L.tr
  have hlin : ∀ Y Y' : Matrix (Fin d) (Fin d) ℂ, L.Q (Y - Y') = L.Q Y - L.Q Y' := by
    intro Y Y'; unfold GlRel.Q
    simp [sub_smul, Finset.sum_sub_distrib]
  have hsm : ∀ (c : ℂ) (Y : Matrix (Fin d) (Fin d) ℂ), L.Q (c • Y) = c • L.Q Y := by
    intro c Y; unfold GlRel.Q
    simp [smul_smul, Finset.smul_sum]
  unfold Yt; rw [hlin, hsm, h1, h2, smul_smul]

lemma siteOp_Us (Y : Matrix (Fin d) (Fin d) ℂ) :
    siteOp (Us (d := d) (s := s) (n := n)) Y = siteHom (Reg d s n) (Fin d) Y := by
  unfold siteOp MU.blk
  conv_rhs => rw [matrix_eq_sum_eu Y]
  simp only [map_sum, map_smul, Us_E, smul_mul_assoc, Matrix.one_mul]
  rfl

lemma Us_ptr (M : Matrix (BigF d s n) (BigF d s n) ℂ) :
    (Us (d := d) (s := s) (n := n)).ptr M = auxHom (Reg d s n) (Fin d) (ptrS M) := siteU_ptr M

/-- Traces against register-`k` operators factor through `τ_Aux = (dim Aux)⁻¹ Tr`. -/
lemma trace_mul_reg (k : Fin n) {X : Matrix (BigF d s n) (BigF d s n) ℂ} (hX : (Vr (s := s) k).Comm X)
    (M : Matrix (SymIdx d s) (SymIdx d s) ℂ) :
    trace (X * regHom k M) = trace X * (((mA d s : ℂ))⁻¹ * trace M) := by
  have hp : (Vr (s := s) k).ptr (regHom k M) = (((mA d s : ℂ))⁻¹ * trace M) • 1 := by
    rw [regHom_apply, Vr, MU.ptr_map, ptr_loc_self, map_smul, map_one]
  rw [← (Vr k).trace_ptr, (Vr k).ptr_mul_left hX, hp, Matrix.mul_smul, Matrix.mul_one,
    trace_smul, smul_eq_mul, mul_comm]

/-- lem:onesite(iv) in the register: `Tr(X G_ab G_ce) = Tr X (K₁ δ_ab δ_ce + K₂ δ_ae δ_bc)`. -/
lemma trace_mul_gg (hd : 2 ≤ d) (k : Fin n) {X : Matrix (BigF d s n) (BigF d s n) ℂ}
    (hX : (Vr (s := s) k).Comm X) (a b c e : Fin d) :
    trace (X * ((Lr k).g a b * (Lr k).g c e))
      = trace X * ((if a = b ∧ c = e then K1 d s else 0) + (if a = e ∧ b = c then K2 d s else 0)) := by
  let τ : Matrix (SymIdx d s) (SymIdx d s) ℂ →ₗ[ℂ] ℂ := ((mA d s : ℂ))⁻¹ • traceLinearMap _ ℂ ℂ
  have hτ : ∀ M, τ M = ((mA d s : ℂ))⁻¹ * trace M := fun M => rfl
  have hτ1 : τ 1 = 1 := by
    rw [hτ, trace_one, Fintype.card_fin]
    exact inv_mul_cancel₀ (by exact_mod_cast (NeZero.ne (mA d s)))
  have hτc : ∀ x y, τ (x * y) = τ (y * x) := by intro x y; rw [hτ, hτ, Matrix.trace_mul_comm]
  have := tau_gg (symRep d s) τ hτ1 hτc hd a b c e
  rw [Lr_g, Lr_g, ← map_mul, loc_mul_loc, ← regHom_apply, trace_mul_reg k hX, ← hτ, this]

/-- Operators on `𝐀 ⊗ ℂ^d`. -/
abbrev Mt (d s n : ℕ) : Type := Matrix (BigF d s n) (BigF d s n) ℂ

/-- The identity-site-letter part of the conjugate of `h` (with `τ_site h = 0`, acting trivially
on register `k`) is `w Σ_ab h_ab G^{(k)}_ab`, `h = Σ_ab h_ab ⊗ e_ab`. -/
lemma ptr_conj_eq (k : Fin n) (T : Mt d s n) (w : ℂ)
    (hTc : ∀ x : Mt d s n, Us.Comm x → (Vr k).Comm x → Commute x Tᴴ)
    (hT : ∀ Y, trace Y = 0 → Us.ptr (Tᴴ * siteOp Us Y * T) = w • (Lr k).Q Y)
    {h : Mt d s n} (hh : Us.ptr h = 0) (hV : (Vr k).Comm h) :
    Us.ptr (Tᴴ * h * T) = w • ∑ a, ∑ b, Us.entr h a b * (Lr k).g a b := by
  have hC : Us.CommF (Us.entr h) := Us.commF_entr h
  have hCV : ∀ a b, (Vr k).Comm (Us.entr h a b) := Us.comm_entr (Vr_Us k) hV
  have hsum : ∑ a, Us.entr h a a = 0 := by rw [Us.sum_entr_diag, hh, smul_zero]
  have hsite : ∀ a b, siteOp Us (Yt a b)
      = Us.E a b - (if a = b then ((d : ℂ))⁻¹ else 0) • (1 : Mt d s n) := by
    intro a b
    rw [siteOp_Us, Yt, map_sub, map_smul, map_one, Us_E]
    rfl
  have hdiag : ∀ (F : Fin d → Fin d → Mt d s n),
      ∑ a, ∑ b, (if a = b then ((d : ℂ))⁻¹ else 0) • F a b = ((d : ℂ))⁻¹ • ∑ a, F a a := by
    intro F
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.smul_sum]
  have e1 : h = ∑ a, ∑ b, Us.entr h a b * siteOp Us (Yt a b) := by
    simp_rw [hsite, Matrix.mul_sub, Finset.sum_sub_distrib, Matrix.mul_smul, Matrix.mul_one]
    rw [hdiag, hsum, smul_zero, sub_zero]
    exact (Us.blk_entr h).symm
  have e2 : Tᴴ * h * T = ∑ a, ∑ b, Us.entr h a b * (Tᴴ * siteOp Us (Yt a b) * T) := by
    conv_lhs => rw [e1]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hc := (hTc _ (hC a b) (hCV a b)).eq
    rw [← Matrix.mul_assoc, ← hc]; simp only [Matrix.mul_assoc]
  have e3 : ∀ a b, Us.ptr (Us.entr h a b * (Tᴴ * siteOp Us (Yt a b) * T))
      = w • (Us.entr h a b * (Lr k).g a b)
        - (w * ((if a = b then ((d : ℂ))⁻¹ else 0) * s)) • Us.entr h a b := by
    intro a b
    rw [Us.ptr_mul_left (hC a b), hT _ (trace_Yt a b), Q_Yt]
    simp only [smul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have e4 : ∑ a, ∑ b, (w * ((if a = b then ((d : ℂ))⁻¹ else 0) * s)) • Us.entr h a b = 0 := by
    simp only [mul_ite, ite_mul, zero_mul, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [← Finset.smul_sum, hsum, smul_zero]
  rw [e2, Us.ptr_sum]
  simp_rw [Us.ptr_sum, e3, Finset.sum_sub_distrib]
  rw [e4, sub_zero, Finset.smul_sum]
  simp_rw [Finset.smul_sum]

/-- The Hilbert–Schmidt pairing of two such identity-site-letter parts (lem:onesite(iv)). -/
lemma trace_S (hd : 2 ≤ d) (k : Fin n) {C C' : Fin d → Fin d → Mt d s n}
    (hCV : ∀ a b, (Vr k).Comm (C a b)) (hCV' : ∀ a b, (Vr k).Comm (C' a b))
    (hsum : ∑ a, C a a = 0) :
    trace ((∑ a, ∑ b, C a b * (Lr k).g a b)ᴴ * ∑ a, ∑ b, C' a b * (Lr k).g a b)
      = K2 d s * ∑ a, ∑ b, trace ((C a b)ᴴ * C' a b) := by
  have hCs : ∀ a b, (Vr k).Comm (C a b)ᴴ := fun a b => star_comm (Vr_star k) (hCV a b)
  have hterm : ∀ a b c e, trace ((C a b * (Lr k).g a b)ᴴ * (C' c e * (Lr k).g c e))
      = trace ((C a b)ᴴ * C' c e) * ((if c = e ∧ b = a then K1 d s else 0)
          + (if c = a ∧ e = b then K2 d s else 0)) := by
    intro a b c e
    rw [conjTranspose_mul]
    have hg : ((Lr (s := s) k).g a b)ᴴ = (Lr k).g b a := Lr_star k a b
    rw [hg]
    have ee : (Lr (s := s) k).g b a * (C a b)ᴴ * (C' c e * (Lr k).g c e)
        = (Lr k).g b a * (((C a b)ᴴ * C' c e) * (Lr k).g c e) := by simp only [Matrix.mul_assoc]
    rw [ee, Matrix.trace_mul_comm, Matrix.mul_assoc,
      trace_mul_gg hd k ((Vr k).comm_mul (hCs a b) (hCV' c e))]
  have p1 : ∀ a b c, ∑ e, trace ((C a b)ᴴ * C' c e) * (if c = e ∧ b = a then K1 d s else 0)
      = if b = a then trace ((C a b)ᴴ * C' c c) * K1 d s else 0 := by
    intro a b c; by_cases hba : b = a
    · simp [hba]
    · simp [hba]
  have p2 : ∀ a b c, ∑ e, trace ((C a b)ᴴ * C' c e) * (if c = a ∧ e = b then K2 d s else 0)
      = if c = a then trace ((C a b)ᴴ * C' c b) * K2 d s else 0 := by
    intro a b c; by_cases hca : c = a
    · simp [hca]
    · simp [hca]
  simp_rw [conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, trace_sum, hterm, mul_add,
    Finset.sum_add_distrib, p1, p2]
  have q1 : ∑ a, ∑ b, ∑ c, (if b = a then trace ((C a b)ᴴ * C' c c) * K1 d s else 0) = 0 := by
    have : ∀ a b, ∑ c, (if b = a then trace ((C a b)ᴴ * C' c c) * K1 d s else 0)
        = if b = a then ∑ c, trace ((C a b)ᴴ * C' c c) * K1 d s else 0 := by
      intro a b; split_ifs <;> simp
    simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul]
    have h0 : ∑ a, ∑ c, trace ((C a a)ᴴ * C' c c) = trace ((∑ a, C a a)ᴴ * ∑ c, C' c c) := by
      rw [conjTranspose_sum, Matrix.sum_mul, trace_sum]
      simp_rw [Matrix.mul_sum, trace_sum]
    rw [h0, hsum, conjTranspose_zero, Matrix.zero_mul, trace_zero, zero_mul]
  have q2 : ∑ a, ∑ b, ∑ c, (if c = a then trace ((C a b)ᴴ * C' c b) * K2 d s else 0)
      = K2 d s * ∑ a, ∑ b, trace ((C a b)ᴴ * C' a b) := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [q1, q2, zero_add]

/-- One fresh register: the identity-site-letter part of the conjugated traceless part has
squared norm `w² d K₂` times that of the traceless part (polarized). -/
theorem key_step (hd : 2 ≤ d) (k : Fin n) (T : Mt d s n) (w : ℝ)
    (hTc : ∀ x : Mt d s n, Us.Comm x → (Vr k).Comm x → Commute x Tᴴ)
    (hT : ∀ Y, trace Y = 0 → Us.ptr (Tᴴ * siteOp Us Y * T) = (w : ℂ) • (Lr k).Q Y)
    {h h' : Mt d s n} (hh : Us.ptr h = 0) (hh' : Us.ptr h' = 0)
    (hV : (Vr k).Comm h) (hV' : (Vr k).Comm h') :
    trace ((Us.ptr (Tᴴ * h * T))ᴴ * Us.ptr (Tᴴ * h' * T))
      = ((w : ℂ) ^ 2 * ((d : ℂ) * K2 d s)) * trace (hᴴ * h') := by
  have hsum : ∀ {h : Mt d s n}, Us.ptr h = 0 → ∑ a, Us.entr h a a = 0 := by
    intro h hh; rw [Us.sum_entr_diag, hh, smul_zero]
  rw [ptr_conj_eq k T w hTc hT hh hV, ptr_conj_eq k T w hTc hT hh' hV']
  simp only [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, trace_smul, smul_eq_mul]
  rw [trace_S hd k (Us.comm_entr (Vr_Us k) hV) (Us.comm_entr (Vr_Us k) hV') (hsum hh)]
  conv_rhs => rw [← Us.blk_entr h, ← Us.blk_entr h']
  rw [trace_blk2 Us Us_Star (Us.commF_entr h) (Us.commF_entr h')]
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  field_simp <;> ring

/-! ### Iteration over the registers -/

/-- `f ↦ f - τ_site f`: the part with traceless site letter. -/
def P1 (X : Mt d s n) : Mt d s n := X - Us.ptr X

lemma ptr_P1 (X : Mt d s n) : Us.ptr (P1 X) = 0 := by
  unfold P1; rw [Us.ptr_sub, Us.ptr_ptr, sub_self]

lemma P1_add_comm (Z : Mt d s n) {p : Mt d s n} (hp : Us.Comm p) : P1 (Z + p) = P1 Z := by
  unfold P1; rw [Us.ptr_add, Us.ptr_of_comm hp]; abel

lemma trace_P1 (x y : Mt d s n) :
    trace ((P1 x)ᴴ * P1 y) = trace (xᴴ * y) - trace ((Us.ptr x)ᴴ * Us.ptr y) :=
  trace_sub_ptr Us Us_Star x y

lemma Vr_comm_ptr (k : Fin n) {X : Mt d s n} (hX : (Vr k).Comm X) : (Vr k).Comm (Us.ptr X) :=
  (Vr k).comm_ptr_of_comm Us (Vr_Us k) hX

lemma Vr_comm_P1 (k : Fin n) {X : Mt d s n} (hX : (Vr k).Comm X) : (Vr k).Comm (P1 X) :=
  (Vr k).comm_sub hX (Vr_comm_ptr k hX)

lemma trace_conj_unitary {m : Type*} [Fintype m] [DecidableEq m] {T : Matrix m m ℂ}
    (hT : T * Tᴴ = 1) (h h' : Matrix m m ℂ) :
    trace ((Tᴴ * h * T)ᴴ * (Tᴴ * h' * T)) = trace (hᴴ * h') := by
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc T Tᴴ, hT, Matrix.one_mul, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, hT, Matrix.mul_one]

/-- One register step on the traceless-site-letter part:
`⟨P(T^* X T), P(T^* X' T)⟩ = (1 - w² d K₂) ⟨P X, P X'⟩` for `X, X'` trivial on register `k`. -/
theorem step_one (hd : 2 ≤ d) (k : Fin n) (T : Mt d s n) (w : ℝ)
    (hTu : Tᴴ * T = 1) (hTu' : T * Tᴴ = 1)
    (hTc : ∀ x : Mt d s n, Us.Comm x → (Vr k).Comm x → Commute x T)
    (hT : ∀ Y, trace Y = 0 → Us.ptr (Tᴴ * siteOp Us Y * T) = (w : ℂ) • (Lr k).Q Y)
    {X X' : Mt d s n} (hV : (Vr k).Comm X) (hV' : (Vr k).Comm X') :
    trace ((P1 (Tᴴ * X * T))ᴴ * P1 (Tᴴ * X' * T))
      = (1 - (w : ℂ) ^ 2 * ((d : ℂ) * K2 d s)) * trace ((P1 X)ᴴ * P1 X') := by
  have hcs : ∀ x : Mt d s n, Us.Comm x → (Vr k).Comm x → Commute x Tᴴ :=
    fun x hU hV => comm_star_of ⟨hTu, hTu'⟩ (hTc x hU hV)
  have hP : ∀ X : Mt d s n, (Vr k).Comm X → P1 (Tᴴ * X * T) = P1 (Tᴴ * P1 X * T) := by
    intro X hX
    have hc : Commute (Us.ptr X) T := hTc _ (Us.comm_ptr X) (Vr_comm_ptr k hX)
    have e : Tᴴ * P1 X * T + Us.ptr X = Tᴴ * X * T := by
      unfold P1
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Tᴴ (Us.ptr X) T, hc.eq,
        ← Matrix.mul_assoc Tᴴ T, hTu, Matrix.one_mul, sub_add_cancel]
    rw [← e, P1_add_comm _ (Us.comm_ptr X)]
  rw [hP X hV, hP X' hV', trace_P1 (Tᴴ * P1 X * T), trace_conj_unitary hTu',
    key_step hd k T w hcs hT (ptr_P1 X) (ptr_P1 X') (Vr_comm_P1 k hV) (Vr_comm_P1 k hV')]
  ring

lemma prod_unitary {T : Fin n → Mt d s n} (hTu : ∀ k, (T k)ᴴ * T k = 1)
    (hTu' : ∀ k, T k * (T k)ᴴ = 1) (l : List (Fin n)) :
    ((l.map T).prod)ᴴ * (l.map T).prod = 1 ∧ (l.map T).prod * ((l.map T).prod)ᴴ = 1 := by
  induction l with
  | nil => simp
  | cons k l ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [List.map_cons, List.prod_cons, conjTranspose_mul]
    constructor
    · calc ((l.map T).prod)ᴴ * (T k)ᴴ * (T k * (l.map T).prod)
          = ((l.map T).prod)ᴴ * ((T k)ᴴ * T k) * (l.map T).prod := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hTu, Matrix.mul_one, h1]
    · calc T k * (l.map T).prod * (((l.map T).prod)ᴴ * (T k)ᴴ)
          = T k * ((l.map T).prod * ((l.map T).prod)ᴴ) * (T k)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h2, Matrix.mul_one, hTu']

/-- Iterating `step_one` over distinct fresh registers. -/
theorem steps (hd : 2 ≤ d) (T : Fin n → Mt d s n) (w : ℝ)
    (hTu : ∀ k, (T k)ᴴ * T k = 1) (hTu' : ∀ k, T k * (T k)ᴴ = 1)
    (hTc : ∀ k (x : Mt d s n), Us.Comm x → (Vr k).Comm x → Commute x (T k))
    (hT : ∀ k Y, trace Y = 0 → Us.ptr ((T k)ᴴ * siteOp Us Y * T k) = (w : ℂ) • (Lr k).Q Y)
    (hTV : ∀ j k, j ≠ k → (Vr (s := s) j).Comm (T k)) (l : List (Fin n)) (hl : l.Nodup)
    (X X' : Mt d s n) (hX : ∀ j ∈ l, (Vr j).Comm X) (hX' : ∀ j ∈ l, (Vr j).Comm X') :
    trace ((P1 (((l.map T).prod)ᴴ * X * (l.map T).prod))ᴴ
        * P1 (((l.map T).prod)ᴴ * X' * (l.map T).prod))
      = (1 - (w : ℂ) ^ 2 * ((d : ℂ) * K2 d s)) ^ l.length * trace ((P1 X)ᴴ * P1 X') := by
  induction l generalizing X X' with
  | nil => simp
  | cons k l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨hk, hl⟩ := hl
    have hconj : ∀ Z : Mt d s n, (((k :: l).map T).prod)ᴴ * Z * ((k :: l).map T).prod
        = ((l.map T).prod)ᴴ * ((T k)ᴴ * Z * T k) * (l.map T).prod := by
      intro Z; simp only [List.map_cons, List.prod_cons, conjTranspose_mul, Matrix.mul_assoc]
    have hcomm : ∀ Z : Mt d s n, (∀ j ∈ k :: l, (Vr j).Comm Z) →
        ∀ j ∈ l, (Vr j).Comm ((T k)ᴴ * Z * T k) := by
      intro Z hZ j hj
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      exact (Vr j).comm_mul ((Vr j).comm_mul (star_comm (Vr_star j) (hTV j k hjk))
        (hZ j (List.mem_cons_of_mem k hj))) (hTV j k hjk)
    have hkk : k ∈ k :: l := List.mem_cons.mpr (Or.inl rfl)
    rw [hconj, hconj, ih hl _ _ (hcomm X hX) (hcomm X' hX'),
      step_one hd k (T k) w (hTu k) (hTu' k) (hTc k) (hT k) (hX k hkk) (hX' k hkk),
      List.length_cons, pow_succ]
    ring

/-- The constant: `w = 1/W_0` gives `w² d K₂ = γ_s/W_0² = p_s`. -/
lemma w_const : ((((Kpz.Wu s 0)⁻¹ : ℝ) : ℂ)) ^ 2 * ((d : ℂ) * K2 d s) = (Kpz.ps d s : ℂ) := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
  have hs1 : (s : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero s)
  unfold Kpz.Wu Kpz.ps K2
  push_cast
  field_simp <;> ring

lemma Vr_comm_site (j : Fin n) (Y : Matrix (Fin d) (Fin d) ℂ) :
    (Vr (s := s) j).Comm (siteHom (Reg d s n) (Fin d) Y) := by
  intro a b; rw [Vr_E]; exact (aux_site_comm _ _).symm

/-- The Gram identity from the register steps, for any list of distinct registers of length `n`. -/
theorem gram_of_steps (hd : 2 ≤ d) (T : Fin n → Mt d s n) (w : ℝ)
    (hTu : ∀ k, (T k)ᴴ * T k = 1) (hTu' : ∀ k, T k * (T k)ᴴ = 1)
    (hTc : ∀ k (x : Mt d s n), Us.Comm x → (Vr k).Comm x → Commute x (T k))
    (hT : ∀ k Y, trace Y = 0 → Us.ptr ((T k)ᴴ * siteOp Us Y * T k) = (w : ℂ) • (Lr k).Q Y)
    (hTV : ∀ j k, j ≠ k → (Vr (s := s) j).Comm (T k))
    (hw : (w : ℂ) ^ 2 * ((d : ℂ) * K2 d s) = (Kpz.ps d s : ℂ))
    (l : List (Fin n)) (hl : l.Nodup) (hlen : l.length = n)
    (Y Y' : Matrix (Fin d) (Fin d) ℂ) (hY : trace Y = 0) (hY' : trace Y' = 0) :
    ((Fintype.card (Reg d s n) : ℂ))⁻¹
        * trace ((ptrS (((l.map T).prod)ᴴ * siteHom (Reg d s n) (Fin d) Y * (l.map T).prod))ᴴ
          * ptrS (((l.map T).prod)ᴴ * siteHom (Reg d s n) (Fin d) Y' * (l.map T).prod))
      = (Kpz.alpha d s n : ℂ) * (((d : ℂ))⁻¹ * trace (Yᴴ * Y')) := by
  have hP : ∀ Y : Matrix (Fin d) (Fin d) ℂ, trace Y = 0 →
      P1 (siteHom (Reg d s n) (Fin d) Y) = siteHom (Reg d s n) (Fin d) Y := by
    intro Y hY
    unfold P1
    rw [← siteOp_Us, ptr_site, hY, mul_zero, zero_smul, sub_zero]
  have hs := steps hd T w hTu hTu' hTc hT hTV l hl _ _ (fun j _ => Vr_comm_site j Y)
    (fun j _ => Vr_comm_site j Y')
  rw [hP Y hY, hP Y' hY', trace_P1, trace_conj_unitary (prod_unitary hTu hTu' l).2, hlen, hw,
    Us_ptr, Us_ptr, conjTranspose_auxHom, ← map_mul, trace_auxHom, conjTranspose_siteHom,
    ← map_mul, trace_siteHom, Fintype.card_fin] at hs
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have hc0 : (Fintype.card (Reg d s n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ha : (Kpz.alpha d s n : ℂ) = 1 - (1 - (Kpz.ps d s : ℂ)) ^ n := by
    unfold Kpz.alpha; push_cast; ring
  have key : ∀ c e t y q : ℂ, c ≠ 0 → e ≠ 0 → c * y - e * t = q * (c * y) →
      c⁻¹ * t = (1 - q) * (e⁻¹ * y) := by
    intro c e t y q hc he h
    have h2 : e * t = (1 - q) * (c * y) := by linear_combination -h
    calc c⁻¹ * t = c⁻¹ * (e⁻¹ * (e * t)) := by rw [← mul_assoc e⁻¹, inv_mul_cancel₀ he, one_mul]
      _ = c⁻¹ * (e⁻¹ * ((1 - q) * (c * y))) := by rw [h2]
      _ = (c⁻¹ * c) * ((1 - q) * (e⁻¹ * y)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hc, one_mul]
  rw [ha]
  exact key _ _ _ _ _ hc0 hd0 hs

/-! ### lem:fresh -/

/-- The stacked gate `𝐕 = R^{(n)} ⋯ R^{(1)}` (registers `n-1, …, 0`), each `R^{(k)} = R(0)`
built from the `Sym^s` generators of register `k`. -/
def Vst (d s n : ℕ) [NeZero d] : Mt d s n :=
  (((List.finRange n).reverse).map (Rr (d := d) (s := s))).prod

/-- `Φ(Y) = τ_site(𝐕^*(1⊗Y)𝐕) ∈ End(𝐀)`. -/
def PhiF (Y : Matrix (Fin d) (Fin d) ℂ) : Matrix (Reg d s n) (Reg d s n) ℂ :=
  ptrS ((Vst d s n)ᴴ * siteHom (Reg d s n) (Fin d) Y * Vst d s n)

/-- `Ψ(Y) = τ_site(𝐕(1⊗Y)𝐕^*) ∈ End(𝐀)`. -/
def PsiF (Y : Matrix (Fin d) (Fin d) ℂ) : Matrix (Reg d s n) (Reg d s n) ℂ :=
  ptrS (Vst d s n * siteHom (Reg d s n) (Fin d) Y * (Vst d s n)ᴴ)

lemma Rr_hT (k : Fin n) (Y : Matrix (Fin d) (Fin d) ℂ) (hY : trace Y = 0) :
    Us.ptr ((Rr (s := s) k)ᴴ * siteOp Us Y * Rr k)
      = ((((Kpz.Wu s 0)⁻¹ : ℝ) : ℂ)) • (Lr k).Q Y := by
  rw [Complex.ofReal_inv]
  exact onesite_iii (Lr_star k) Us_star (Lr_comm k) 0 Y hY

lemma Rr_hT' (k : Fin n) (Y : Matrix (Fin d) (Fin d) ℂ) (hY : trace Y = 0) :
    Us.ptr ((Rr (s := s) k)ᴴᴴ * siteOp Us Y * (Rr k)ᴴ)
      = ((((Kpz.Wu s 0)⁻¹ : ℝ) : ℂ)) • (Lr k).Q Y := by
  rw [Complex.ofReal_inv, conjTranspose_conjTranspose]
  exact onesite_iii' (Lr_star k) Us_star (Lr_comm k) 0 Y hY

lemma prod_map_conjTranspose (l : List (Fin n)) :
    (l.map fun k => (Rr (d := d) (s := s) k)ᴴ).prod = ((l.reverse.map (Rr (d := d) (s := s))).prod)ᴴ := by
  induction l with
  | nil => simp
  | cons k l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.reverse_cons, List.map_append, List.prod_append,
      conjTranspose_mul]
    simp

/-- **lem:fresh**, first map: `Y ↦ τ_site(𝐕^*(1⊗Y)𝐕)` has Gram operator `α_n id` on traceless
`Y` for the normalized Hilbert–Schmidt products of `End(𝐀)` and `M_d(ℂ)`. -/
theorem fresh (hd : 2 ≤ d) (Y Y' : Matrix (Fin d) (Fin d) ℂ) (hY : trace Y = 0)
    (hY' : trace Y' = 0) :
    ((Fintype.card (Reg d s n) : ℂ))⁻¹ * trace ((PhiF (s := s) (n := n) Y)ᴴ * PhiF Y')
      = (Kpz.alpha d s n : ℂ) * (((d : ℂ))⁻¹ * trace (Yᴴ * Y')) :=
  gram_of_steps hd Rr _ (fun k => (Rr_unitary k).1) (fun k => (Rr_unitary k).2)
    (fun k _ hU hV => comm_Rr hU hV) Rr_hT (fun _ _ h => Vr_comm_Rr h) w_const
    _ (List.nodup_reverse.mpr (List.nodup_finRange n))
    (by rw [List.length_reverse, List.length_finRange]) Y Y' hY hY'

/-- **lem:fresh**, second map: `Y ↦ τ_site(𝐕(1⊗Y)𝐕^*)` has Gram operator `α_n id`. -/
theorem fresh' (hd : 2 ≤ d) (Y Y' : Matrix (Fin d) (Fin d) ℂ) (hY : trace Y = 0)
    (hY' : trace Y' = 0) :
    ((Fintype.card (Reg d s n) : ℂ))⁻¹ * trace ((PsiF (s := s) (n := n) Y)ᴴ * PsiF Y')
      = (Kpz.alpha d s n : ℂ) * (((d : ℂ))⁻¹ * trace (Yᴴ * Y')) := by
  have h := gram_of_steps hd (fun k => (Rr (d := d) (s := s) k)ᴴ) _
    (fun k => by rw [conjTranspose_conjTranspose]; exact (Rr_unitary k).2)
    (fun k => by rw [conjTranspose_conjTranspose]; exact (Rr_unitary k).1)
    (fun k _ hU hV => comm_star_of (Rr_unitary k) (comm_Rr hU hV)) Rr_hT'
    (fun _ _ h => star_comm (Vr_star _) (Vr_comm_Rr h)) w_const
    (List.finRange n) (List.nodup_finRange n) (List.length_finRange) Y Y' hY hY'
  rw [prod_map_conjTranspose, conjTranspose_conjTranspose] at h
  exact h

end Kpz.CurrentBound
