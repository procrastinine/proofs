import Kpz.CurrentBound.Covariance

/-!
# Equivariance of the block channel and the adjoint component

For a frame on `Aux ⊗ (ℂ^d)^{⊗r}` with the standard matrix units (`Frame.IsStd`) and a unitary
`g ∈ U(d)`:

* the pattern projections `P_S` commute with the conjugation by `1 ⊗ g^{⊗r}` (`IsStd.PS_conj`);
* if `u ⊗ g^{⊗r}` commutes with every gate (`u` a unitary on `Aux`), then (after
  eq:finite-channel) the channels `𝒯_G` commute with the conjugation by `1 ⊗ g^{⊗r}` on the
  `V`-commutant (`IsStd.chan_conj`).

For the concrete frame `Fc` (`Fc_isStd`), `GA g = ρ(g) ⊗ g^{⊗r}` commutes with every gate
(`GA_R`), and `Ac` is the adjoint component (lem:adjoint-scalar): the span of the vectors `Φ(q)`
with `q` traceless and `Φ : M_d(ℂ) → 1 ⊗ Alg_I` linear and `U(d)`-equivariant. (This is the sum of
the images of the equivariant maps from the adjoint representation, i.e. the adjoint isotypic
component.) `Ac` lies in the `V`-commutant and is invariant under `P_S` and `𝒯`.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker

namespace Kpz.CurrentBound

open Kpz.Lax

/-! ### Conjugation by a unitary fixing the gates -/

namespace Frame

section ConjGates

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d r : ℕ} {n : Type*} [Fintype n]
  [DecidableEq n] (F : Frame ι d r n) {K K' : Matrix ι ι ℂ}

lemma Phi_conj (hK : K * K' = 1) (hK' : K' * K = 1) (hR : ∀ j, K * F.R j = F.R j * K)
    (j : Fin r) (y : Matrix ι ι ℂ) : F.Phi j (K * y * K') = K * F.Phi j y * K' := by
  have h2 : K' * F.R j = F.R j * K' := by
    calc K' * F.R j = K' * (F.R j * K) * K' := by
          rw [Matrix.mul_assoc K', Matrix.mul_assoc (F.R j), hK, Matrix.mul_one]
      _ = K' * (K * F.R j) * K' := by rw [hR j]
      _ = F.R j * K' := by rw [← Matrix.mul_assoc, hK', Matrix.one_mul]
  rw [Phi_apply, Phi_apply, F.R_star]
  calc -F.R j * (K * y * K') * F.R j = -(F.R j * K) * y * (K' * F.R j) := by
        simp only [Matrix.mul_assoc, Matrix.neg_mul]
    _ = -(K * F.R j) * y * (F.R j * K') := by rw [hR j, h2]
    _ = _ := by simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]

lemma conjL_conj (hK : K * K' = 1) (hK' : K' * K = 1) (hR : ∀ j, K * F.R j = F.R j * K) :
    ∀ (l : List (Fin r)) (y : Matrix ι ι ℂ), F.conjL l (K * y * K') = K * F.conjL l y * K'
  | [], _ => rfl
  | j :: l, y => by
    rw [conjL_cons, conjL_cons, F.Phi_conj hK hK' hR, conjL_conj hK hK' hR l]

end ConjGates

/-! ### Frames on `Aux ⊗ (ℂ^d)^{⊗r}` with the standard matrix units -/

section Std

variable {α : Type} [Fintype α] [DecidableEq α] {d r : ℕ} (F : Frame (α × Cfg d r) d r α)

/-- The auxiliary and site matrix units of `F` are the standard ones of `Aux ⊗ (ℂ^d)^{⊗r}`. -/
structure IsStd : Prop where
  V_eq : F.V = (stdMU α).map (auxHom α (Cfg d r))
  U_eq : ∀ j, F.U j = (siteMU j).map (siteHom α (Cfg d r))

variable {F}

namespace IsStd

variable (hF : F.IsStd)
include hF

lemma V_E (a b : α) : F.V.E a b = auxHom α (Cfg d r) (Matrix.single a b 1) := by
  rw [hF.V_eq]; rfl

lemma U_E (j : Fin r) (a b : Fin d) :
    (F.U j).E a b = siteHom α (Cfg d r) (loc j (eu a b)) := by
  rw [hF.U_eq]; rfl

lemma Vptr (z : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) :
    F.V.ptr z = siteHom α (Cfg d r) (ptrA z) := by
  rw [hF.V_eq]; exact stdMU_ptr z

lemma VComm_siteHom (Y : Matrix (Cfg d r) (Cfg d r) ℂ) : F.V.Comm (siteHom α (Cfg d r) Y) :=
  fun a b => by rw [hF.V_E]; exact (aux_site_comm _ _).symm

lemma eq_siteHom [Nonempty α] {z : Matrix (α × Cfg d r) (α × Cfg d r) ℂ} (hz : F.V.Comm z) :
    z = siteHom α (Cfg d r) (ptrA z) := by
  rw [← hF.Vptr, F.V.ptr_of_comm hz]

lemma comm_aux [Nonempty α] {z : Matrix (α × Cfg d r) (α × Cfg d r) ℂ} (hz : F.V.Comm z)
    (M : Matrix α α ℂ) : auxHom α (Cfg d r) M * z = z * auxHom α (Cfg d r) M := by
  rw [hF.eq_siteHom hz]; exact aux_site_comm _ _

/-- The commutant of the site units at `j`. -/
lemma siteMU_comm [Nonempty α] {j : Fin r} {Y : Matrix (Cfg d r) (Cfg d r) ℂ}
    (h : (F.U j).Comm (siteHom α (Cfg d r) Y)) : (siteMU j).Comm Y := by
  intro a b
  have := h a b
  rw [hF.U_E, ← map_mul, ← map_mul] at this
  rw [siteMU_E]
  exact siteHom_injective this

variable [NeZero d] {g : Matrix (Fin d) (Fin d) ℂ}

lemma Vptr_aux_conj [Nonempty α] {u : Matrix α α ℂ} (hu : u * uᴴ = 1)
    (w : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) :
    F.V.ptr (auxHom α (Cfg d r) u * w * auxHom α (Cfg d r) uᴴ) = F.V.ptr w := by
  have hu' : uᴴ * u = 1 := mul_eq_one_comm.mp hu
  have hpc := MU.ptr_conj F.V (auxHom α (Cfg d r) u) (auxHom α (Cfg d r) uᴴ)
    (by rw [← map_mul, hu, map_one]) uᴴ (by rw [conjTranspose_conjTranspose, hu'])
    (by
      intro a b
      rw [hF.V_E, ← map_mul, ← map_mul]
      have := conj_single uᴴ a b
      rw [conjTranspose_conjTranspose] at this
      rw [this]
      simp only [map_sum, map_smul, hF.V_E]) w
  rw [hpc, hF.comm_aux (F.V.comm_ptr w) u, Matrix.mul_assoc, ← map_mul, hu, map_one,
    Matrix.mul_one]

lemma Vptr_site_conj (g : Matrix (Fin d) (Fin d) ℂ) (w : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) :
    F.V.ptr (siteHom α (Cfg d r) (tp g) * w * siteHom α (Cfg d r) (tp gᴴ))
      = siteHom α (Cfg d r) (tp g) * F.V.ptr w * siteHom α (Cfg d r) (tp gᴴ) := by
  rw [F.V.ptr_mul_right (hF.VComm_siteHom _), F.V.ptr_mul_left (hF.VComm_siteHom _)]

/-- After eq:finite-channel: if `u ⊗ g^{⊗r}` commutes with every gate, `𝒯_G` commutes with the
conjugation by `1 ⊗ g^{⊗r}` on the `V`-commutant. -/
lemma chan_conj [Nonempty α] {u : Matrix α α ℂ} (hu : u * uᴴ = 1) (hg : g * gᴴ = 1)
    (hR : ∀ j, (u ⊗ₖ (tp g : Matrix (Cfg d r) (Cfg d r) ℂ)) * F.R j
      = F.R j * (u ⊗ₖ (tp g : Matrix (Cfg d r) (Cfg d r) ℂ)))
    (G : Finset (Fin r)) {x : Matrix (α × Cfg d r) (α × Cfg d r) ℂ} (hx : F.V.Comm x) :
    F.chan G (siteHom α (Cfg d r) (tp g) * x * siteHom α (Cfg d r) (tp gᴴ))
      = siteHom α (Cfg d r) (tp g) * F.chan G x * siteHom α (Cfg d r) (tp gᴴ) := by
  set K : Matrix (α × Cfg d r) (α × Cfg d r) ℂ := u ⊗ₖ (tp g : Matrix (Cfg d r) (Cfg d r) ℂ)
  set K' : Matrix (α × Cfg d r) (α × Cfg d r) ℂ := uᴴ ⊗ₖ (tp gᴴ : Matrix (Cfg d r) (Cfg d r) ℂ)
  have hK : K * K' = 1 := by
    rw [← mul_kronecker_mul, hu, tp_mul, hg, tp_one, one_kronecker_one]
  have hK' : K' * K = 1 := by
    rw [← mul_kronecker_mul, mul_eq_one_comm.mp hu, tp_mul, mul_eq_one_comm.mp hg, tp_one,
      one_kronecker_one]
  have e1 : K = auxHom α (Cfg d r) u * siteHom α (Cfg d r) (tp g) := by
    rw [auxHom_apply, siteHom_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have e2 : K' = siteHom α (Cfg d r) (tp gᴴ) * auxHom α (Cfg d r) uᴴ := by
    rw [auxHom_apply, siteHom_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hKy : ∀ y, K * y * K' = auxHom α (Cfg d r) u
      * (siteHom α (Cfg d r) (tp g) * y * siteHom α (Cfg d r) (tp gᴴ)) * auxHom α (Cfg d r) uᴴ := by
    intro y; rw [e1, e2]; simp only [Matrix.mul_assoc]
  have hx' : siteHom α (Cfg d r) (tp g) * x * siteHom α (Cfg d r) (tp gᴴ) = K * x * K' := by
    rw [hKy]
    have hc : auxHom α (Cfg d r) u * (siteHom α (Cfg d r) (tp g) * x * siteHom α (Cfg d r) (tp gᴴ))
        = (siteHom α (Cfg d r) (tp g) * x * siteHom α (Cfg d r) (tp gᴴ)) * auxHom α (Cfg d r) u := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_site_comm, Matrix.mul_assoc _ _ x,
        hF.comm_aux hx, Matrix.mul_assoc, Matrix.mul_assoc, aux_site_comm]
      simp only [Matrix.mul_assoc]
    rw [hc, Matrix.mul_assoc (siteHom α (Cfg d r) (tp g) * x * siteHom α (Cfg d r) (tp gᴴ)),
      ← map_mul, hu, map_one, Matrix.mul_one]
  rw [hx', chan_apply, chan_apply, F.conjL_conj hK hK' hR, hKy, hF.Vptr_aux_conj hu,
    hF.Vptr_site_conj]

lemma ptr_site_conj (hg : g * gᴴ = 1) (j : Fin r) (x : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) :
    (F.U j).ptr (siteHom α (Cfg d r) (tp g) * x * siteHom α (Cfg d r) (tp gᴴ))
      = siteHom α (Cfg d r) (tp g) * (F.U j).ptr x * siteHom α (Cfg d r) (tp gᴴ) := by
  have hg' : gᴴ * g = 1 := mul_eq_one_comm.mp hg
  refine MU.ptr_conj (F.U j) _ _ (by rw [← map_mul, tp_mul, hg, tp_one, map_one]) gᴴ
    (by rw [conjTranspose_conjTranspose, hg']) ?_ x
  intro a b
  rw [hF.U_E, ← map_mul, ← map_mul]
  have h1 : (tp gᴴ : Matrix (Cfg d r) (Cfg d r) ℂ) * loc j (eu a b) * tp g
      = loc j (gᴴ * eu a b * g) := by
    rw [tp_loc (by rw [conjTranspose_conjTranspose, hg]), conjTranspose_conjTranspose,
      Matrix.mul_assoc, tp_mul, hg', tp_one, Matrix.mul_one]
  rw [h1]
  have e2 : gᴴ * eu a b * g = ∑ a', ∑ b', (gᴴ a' a * star (gᴴ b' b)) • eu a' b' := by
    have := conj_single gᴴ a b
    rw [conjTranspose_conjTranspose] at this
    unfold eu; exact this
  rw [e2]
  simp only [loc_sum, loc_smul, map_sum, map_smul, hF.U_E]

lemma pi_site_conj (hg : g * gᴴ = 1) (S : Finset (Fin r)) (j : Fin r)
    (x : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) :
    F.pi S j (siteHom α (Cfg d r) (tp g) * x * siteHom α (Cfg d r) (tp gᴴ))
      = siteHom α (Cfg d r) (tp g) * F.pi S j x * siteHom α (Cfg d r) (tp gᴴ) := by
  rw [pi_apply, pi_apply]
  split_ifs
  · rw [hF.ptr_site_conj hg, Matrix.mul_sub, Matrix.sub_mul]
  · exact hF.ptr_site_conj hg j x

lemma PSl_site_conj (hg : g * gᴴ = 1) (S : Finset (Fin r)) :
    ∀ (l : List (Fin r)) (x : Matrix (α × Cfg d r) (α × Cfg d r) ℂ),
      F.PSl S l (siteHom α (Cfg d r) (tp g) * x * siteHom α (Cfg d r) (tp gᴴ))
        = siteHom α (Cfg d r) (tp g) * F.PSl S l x * siteHom α (Cfg d r) (tp gᴴ)
  | [], _ => rfl
  | j :: l, x => by rw [PSl_cons, PSl_cons, PSl_site_conj hg S l, hF.pi_site_conj hg]

/-- The pattern projections `P_S` commute with the conjugation by `1 ⊗ g^{⊗r}`. -/
lemma PS_conj (hg : g * gᴴ = 1) (S : Finset (Fin r)) (x : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) :
    F.PS S (siteHom α (Cfg d r) (tp g) * x * siteHom α (Cfg d r) (tp gᴴ))
      = siteHom α (Cfg d r) (tp g) * F.PS S x * siteHom α (Cfg d r) (tp gᴴ) :=
  hF.PSl_site_conj hg S (lI r) x

end IsStd

end Std

end Frame

variable {d s r : ℕ} [NeZero d]

lemma Fc_isStd : (Fc d s r).IsStd := ⟨rfl, fun _ => rfl⟩

lemma Fc_L_g (a b : Fin d) :
    (Lc d s r).g a b = auxHom (SymIdx d s) (Cfg d r) (symG a b) := rfl

lemma Fc_U_E (j : Fin r) (a b : Fin d) :
    ((Fc d s r).U j).E a b = siteHom (SymIdx d s) (Cfg d r) (loc j (eu a b)) := rfl

lemma Fc_V_E (a b : SymIdx d s) :
    (Fc d s r).V.E a b = auxHom (SymIdx d s) (Cfg d r) (Matrix.single a b 1) := rfl

lemma comm_aux_of_VComm {z : Matrix (Big d s r) (Big d s r) ℂ} (hz : (Fc d s r).V.Comm z)
    (M : Matrix (SymIdx d s) (SymIdx d s) ℂ) :
    auxHom (SymIdx d s) (Cfg d r) M * z = z * auxHom (SymIdx d s) (Cfg d r) M :=
  Fc_isStd.comm_aux hz M

lemma VComm_siteHom (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (Fc d s r).V.Comm (siteHom (SymIdx d s) (Cfg d r) Y) :=
  Fc_isStd.VComm_siteHom Y

lemma Vptr_eq (z : Matrix (Big d s r) (Big d s r) ℂ) :
    (Fc d s r).V.ptr z = siteHom (SymIdx d s) (Cfg d r) (ptrA z) :=
  Fc_isStd.Vptr z

lemma VComm_eq_siteHom {z : Matrix (Big d s r) (Big d s r) ℂ} (hz : (Fc d s r).V.Comm z) :
    z = siteHom (SymIdx d s) (Cfg d r) (ptrA z) :=
  Fc_isStd.eq_siteHom hz

/-! ### The group action -/

/-- `Ĝ = 1 ⊗ g^{⊗r}`. -/
def Gs (g : Matrix (Fin d) (Fin d) ℂ) : Matrix (Big d s r) (Big d s r) ℂ :=
  siteHom (SymIdx d s) (Cfg d r) (tp g)

/-- `ρ(g) ⊗ g^{⊗r}`. -/
def GA (g : Matrix (Fin d) (Fin d) ℂ) : Matrix (Big d s r) (Big d s r) ℂ :=
  rhoA g ⊗ₖ (tp g : Matrix (Cfg d r) (Cfg d r) ℂ)

section Unitary

variable {g : Matrix (Fin d) (Fin d) ℂ}

lemma GA_mul (g h : Matrix (Fin d) (Fin d) ℂ) :
    (GA g : Matrix (Big d s r) (Big d s r) ℂ) * GA h = GA (g * h) := by
  unfold GA; rw [← mul_kronecker_mul, rhoA_mul, tp_mul]

lemma GA_one : (GA (1 : Matrix (Fin d) (Fin d) ℂ) : Matrix (Big d s r) (Big d s r) ℂ) = 1 := by
  unfold GA; rw [rhoA_one, tp_one, one_kronecker_one]

lemma GA_inv (hg : g * gᴴ = 1) : (GA g : Matrix (Big d s r) (Big d s r) ℂ) * GA gᴴ = 1 := by
  rw [GA_mul, hg, GA_one]

lemma GA_inv' (hg : g * gᴴ = 1) : (GA gᴴ : Matrix (Big d s r) (Big d s r) ℂ) * GA g = 1 := by
  rw [GA_mul, mul_eq_one_comm.mp hg, GA_one]

lemma GA_aux (hg : g * gᴴ = 1) (M : Matrix (SymIdx d s) (SymIdx d s) ℂ) :
    (GA g : Matrix (Big d s r) (Big d s r) ℂ) * auxHom _ _ M * GA gᴴ
      = auxHom _ _ (rhoA g * M * rhoA gᴴ) := by
  unfold GA
  rw [auxHom_apply, auxHom_apply, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    tp_mul, hg, tp_one]

lemma GA_site (hg : g * gᴴ = 1) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (GA g : Matrix (Big d s r) (Big d s r) ℂ) * siteHom _ _ Y * GA gᴴ
      = siteHom _ _ (tp g * Y * tp gᴴ) := by
  unfold GA
  rw [siteHom_apply, siteHom_apply, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    rhoA_mul, hg, rhoA_one]

lemma GA_L (hg : g * gᴴ = 1) (a b : Fin d) :
    (GA g : Matrix (Big d s r) (Big d s r) ℂ) * (Lc d s r).g a b * GA gᴴ
      = ∑ a', ∑ b', (g a' a * star (g b' b)) • (Lc d s r).g a' b' := by
  rw [Fc_L_g, GA_aux hg, ← rhoA_conjTranspose, rhoA_symG (mul_eq_one_comm.mp hg)]
  simp only [map_sum, map_smul, Fc_L_g]

lemma GA_U (hg : g * gᴴ = 1) (j : Fin r) (a b : Fin d) :
    (GA g : Matrix (Big d s r) (Big d s r) ℂ) * ((Fc d s r).U j).E a b * GA gᴴ
      = ∑ a', ∑ b', (g a' a * star (g b' b)) • ((Fc d s r).U j).E a' b' := by
  rw [Fc_U_E, GA_site hg, ← tp_conjTranspose, tp_loc (mul_eq_one_comm.mp hg), Matrix.mul_assoc,
    tp_unitary hg, Matrix.mul_one]
  have e2 : g * eu a b * gᴴ = ∑ a', ∑ b', (g a' a * star (g b' b)) • eu a' b' := by
    unfold eu; exact conj_single g a b
  rw [e2]
  simp only [loc_sum, loc_smul, map_sum, map_smul, Fc_U_E]

lemma GA_X (hg : g * gᴴ = 1) (j : Fin r) :
    (GA g : Matrix (Big d s r) (Big d s r) ℂ) * Xop (Lc d s r) ((Fc d s r).U j) * GA gᴴ
      = Xop (Lc d s r) ((Fc d s r).U j) := by
  unfold Xop MU.blk
  have hsplit : ∀ x y : Fin d, (GA g : Matrix (Big d s r) (Big d s r) ℂ)
      * ((Lc d s r).g y x * ((Fc d s r).U j).E x y) * GA gᴴ
      = (GA g * (Lc d s r).g y x * GA gᴴ) * (GA g * ((Fc d s r).U j).E x y * GA gᴴ) := by
    intro x y
    calc (GA g : Matrix (Big d s r) (Big d s r) ℂ)
          * ((Lc d s r).g y x * ((Fc d s r).U j).E x y) * GA gᴴ
        = GA g * (Lc d s r).g y x * (GA gᴴ * GA g) * ((Fc d s r).U j).E x y * GA gᴴ := by
          rw [GA_inv' hg]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul, hsplit]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact inv_sum g hg (fun a b => (Lc d s r).g a b) (fun a b => ((Fc d s r).U j).E a b)
    (fun a b => GA g * (Lc d s r).g a b * GA gᴴ) (fun a b => GA g * ((Fc d s r).U j).E a b * GA gᴴ)
    (GA_L hg) (GA_U hg j)

lemma GA_R (hg : g * gᴴ = 1) (j : Fin r) :
    (GA g : Matrix (Big d s r) (Big d s r) ℂ) * (Fc d s r).R j = (Fc d s r).R j * GA g := by
  have h1 : (GA g : Matrix (Big d s r) (Big d s r) ℂ) * (Fc d s r).R j * GA gᴴ = (Fc d s r).R j := by
    rw [Fc_R]
    unfold Rop Zop
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_one, GA_inv hg, ← Fc_U, GA_X hg]
  calc (GA g : Matrix (Big d s r) (Big d s r) ℂ) * (Fc d s r).R j
      = GA g * (Fc d s r).R j * (GA gᴴ * GA g) := by rw [GA_inv' hg, Matrix.mul_one]
    _ = (GA g * (Fc d s r).R j * GA gᴴ) * GA g := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1]

lemma Vptr_aux_conj {u : Matrix (SymIdx d s) (SymIdx d s) ℂ} (hu : u * uᴴ = 1)
    (w : Matrix (Big d s r) (Big d s r) ℂ) :
    (Fc d s r).V.ptr (auxHom _ _ u * w * auxHom _ _ uᴴ) = (Fc d s r).V.ptr w :=
  Fc_isStd.Vptr_aux_conj hu w

lemma Vptr_site_conj (g : Matrix (Fin d) (Fin d) ℂ) (w : Matrix (Big d s r) (Big d s r) ℂ) :
    (Fc d s r).V.ptr (Gs g * w * Gs gᴴ) = Gs g * (Fc d s r).V.ptr w * Gs gᴴ :=
  Fc_isStd.Vptr_site_conj g w

/-- After eq:finite-channel: `𝒯_G` commutes with the conjugation action on the `V`-commutant. -/
lemma chan_conj (hg : g * gᴴ = 1) (G : Finset (Fin r)) {x : Matrix (Big d s r) (Big d s r) ℂ}
    (hx : (Fc d s r).V.Comm x) :
    (Fc d s r).chan G (Gs g * x * Gs gᴴ) = Gs g * (Fc d s r).chan G x * Gs gᴴ :=
  Fc_isStd.chan_conj (rhoA_unitary hg) hg (fun j => GA_R hg j) G hx

lemma ptr_site_conj (hg : g * gᴴ = 1) (j : Fin r) (x : Matrix (Big d s r) (Big d s r) ℂ) :
    ((Fc d s r).U j).ptr (Gs g * x * Gs gᴴ) = Gs g * ((Fc d s r).U j).ptr x * Gs gᴴ :=
  Fc_isStd.ptr_site_conj hg j x

lemma pi_site_conj (hg : g * gᴴ = 1) (S : Finset (Fin r)) (j : Fin r)
    (x : Matrix (Big d s r) (Big d s r) ℂ) :
    (Fc d s r).pi S j (Gs g * x * Gs gᴴ) = Gs g * (Fc d s r).pi S j x * Gs gᴴ :=
  Fc_isStd.pi_site_conj hg S j x

lemma PSl_site_conj (hg : g * gᴴ = 1) (S : Finset (Fin r)) :
    ∀ (l : List (Fin r)) (x : Matrix (Big d s r) (Big d s r) ℂ),
      (Fc d s r).PSl S l (Gs g * x * Gs gᴴ) = Gs g * (Fc d s r).PSl S l x * Gs gᴴ :=
  Fc_isStd.PSl_site_conj hg S

lemma PS_conj (hg : g * gᴴ = 1) (S : Finset (Fin r)) (x : Matrix (Big d s r) (Big d s r) ℂ) :
    (Fc d s r).PS S (Gs g * x * Gs gᴴ) = Gs g * (Fc d s r).PS S x * Gs gᴴ :=
  Fc_isStd.PS_conj hg S x

end Unitary

/-! ### The adjoint component -/

variable (d s r) in
/-- Linear `U(d)`-equivariant maps from `M_d(ℂ)` into the `V`-commutant `1 ⊗ Alg_I`. -/
def IsEqv (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Big d s r) (Big d s r) ℂ) : Prop :=
  (∀ q, (Fc d s r).V.Comm (Φ q)) ∧
    ∀ g : Matrix (Fin d) (Fin d) ℂ, g * gᴴ = 1 → ∀ q, Φ (g * q * gᴴ) = Gs g * Φ q * Gs gᴴ

variable (d s r) in
/-- The adjoint component `𝒜_I` (embedded as `1 ⊗ 𝒜_I`). -/
def Ac : Submodule ℂ (Matrix (Big d s r) (Big d s r) ℂ) :=
  Submodule.span ℂ {z | ∃ Φ, IsEqv d s r Φ ∧ ∃ q : Matrix (Fin d) (Fin d) ℂ, trace q = 0 ∧ z = Φ q}

variable (d s r) in
/-- The `V`-commutant as a submodule. -/
def VComm : Submodule ℂ (Matrix (Big d s r) (Big d s r) ℂ) where
  carrier := {z | (Fc d s r).V.Comm z}
  add_mem' hx hy := (Fc d s r).V.comm_add hx hy
  zero_mem' := by
    show (Fc d s r).V.Comm 0
    intro a b; simp
  smul_mem' c _ hx := (Fc d s r).V.comm_smul c hx

lemma Ac_VComm {z : Matrix (Big d s r) (Big d s r) ℂ} (hz : z ∈ Ac d s r) :
    (Fc d s r).V.Comm z := by
  have : Ac d s r ≤ VComm d s r := by
    refine Submodule.span_le.mpr ?_
    rintro z ⟨Φ, hΦ, q, -, rfl⟩
    exact hΦ.1 q
  exact this hz

lemma Ac_map (T : Matrix (Big d s r) (Big d s r) ℂ →ₗ[ℂ] Matrix (Big d s r) (Big d s r) ℂ)
    (hT : ∀ z, (Fc d s r).V.Comm z → (Fc d s r).V.Comm (T z))
    (hTg : ∀ g : Matrix (Fin d) (Fin d) ℂ, g * gᴴ = 1 → ∀ z, (Fc d s r).V.Comm z →
      T (Gs g * z * Gs gᴴ) = Gs g * T z * Gs gᴴ)
    {z : Matrix (Big d s r) (Big d s r) ℂ} (hz : z ∈ Ac d s r) : T z ∈ Ac d s r := by
  have : Ac d s r ≤ (Ac d s r).comap T := by
    refine Submodule.span_le.mpr ?_
    rintro z ⟨Φ, hΦ, q, hq, rfl⟩
    show T (Φ q) ∈ Ac d s r
    refine Submodule.subset_span ⟨T ∘ₗ Φ, ⟨fun q => hT _ (hΦ.1 q), fun g hg q => ?_⟩, q, hq, rfl⟩
    simp only [LinearMap.comp_apply]
    rw [hΦ.2 g hg q, hTg g hg _ (hΦ.1 q)]
  exact this hz

lemma Ac_PS (S : Finset (Fin r)) {z : Matrix (Big d s r) (Big d s r) ℂ} (hz : z ∈ Ac d s r) :
    (Fc d s r).PS S z ∈ Ac d s r :=
  Ac_map ((Fc d s r).PS S) (fun z hz => (Fc d s r).VComm_PSl S (lI r) hz)
    (fun g hg z _ => PS_conj hg S z) hz

lemma Ac_chan (G : Finset (Fin r)) {z : Matrix (Big d s r) (Big d s r) ℂ} (hz : z ∈ Ac d s r) :
    (Fc d s r).chan G z ∈ Ac d s r :=
  Ac_map ((Fc d s r).chan G) (fun z _ => by rw [Frame.chan_apply]; exact (Fc d s r).V.comm_ptr _)
    (fun g hg z hz => chan_conj hg G hz) hz

lemma ptrA_siteHom (X : Matrix (Cfg d r) (Cfg d r) ℂ) :
    ptrA (siteHom (SymIdx d s) (Cfg d r) X) = X := by
  apply siteHom_injective (α := SymIdx d s)
  rw [← Vptr_eq]
  exact (Fc d s r).V.ptr_of_comm (VComm_siteHom X)

end Kpz.CurrentBound
