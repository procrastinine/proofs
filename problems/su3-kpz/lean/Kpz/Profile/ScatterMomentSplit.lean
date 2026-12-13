import Kpz.Profile.ScatterMomentDirection
import Kpz.Profile.ScatterAdjacentTrace
import Kpz.Profile.WaveContactContraction

/-!
# Splitting a transported auxiliary charge

Conservation of the two auxiliary charges identifies both components of
the transported charge from one scalar. Its overlap with the other register
is the original variance less half the squared discrepancy. Its overlap with
the same register is that half discrepancy.
-/

noncomputable section

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows.Gate Kpz.LaxFamily
open scoped Kronecker ComplexConjugate

namespace Kpz.Profile.Cut.Contact

open Scatter RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d a s : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

lemma transport_total_mixed {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {b t : ℕ} (R : RectangleModule ι d a s) (W : RectangleModule κ d b t)
    (ha : a ≤ d) (hb : b ≤ d)
    {u v : ℝ} {U : unitaryGroup (ι × κ) ℂ}
    (he : (R.evaluation ha).Exchanges (W.evaluation hb) u v U) (ht : trace q = 0) :
    let A := auxHom ι κ (R.action q)
    let B := siteHom ι κ (W.action q)
    U.valᴴ * A * U.val + U.valᴴ * B * U.val = A + B := by
  let X := (auxHom ι κ).mapMatrix R.centered
  let Y := (siteHom ι κ).mapMatrix W.centered
  have hu : U.valᴴ * U.val = 1 := UnitaryGroup.star_mul_self U
  have h := (exchange_flatten (X := X) (Y := Y) he.2).total
  have hxy : conjugatedBlock U.valᴴ U.val (X + Y) = X + Y := by
    apply flatten.injective
    rw [conjugatedBlock_flatten,map_add,Matrix.mul_assoc,← h,←Matrix.mul_assoc,←map_mul,
      hu,map_one,Matrix.one_mul]
  have hq := congrArg (contract q) hxy
  have hplus : contract q (X + Y) = contract q X + contract q Y := by
    simp only [contract,Matrix.add_apply,smul_add,Finset.sum_add_distrib]
  rw [conjugatedBlock_contract,hplus] at hq
  unfold X Y at hq
  rw [contract_map,contract_map,centered_contract R ht,centered_contract W ht,Matrix.mul_add,Matrix.add_mul] at hq
  exact hq

lemma transport_total (R : RectangleModule ι d a s) (ha : a ≤ d)
    {u v : ℝ} {U : unitaryGroup (ι × ι) ℂ}
    (he : (R.evaluation ha).Exchanges (R.evaluation ha) u v U) (ht : trace q = 0) :
    let A := auxHom ι ι (R.action q)
    let B := siteHom ι ι (R.action q)
    U.valᴴ * A * U.val + U.valᴴ * B * U.val = A + B :=
  transport_total_mixed R R ha ha he ht

omit [DecidableEq ι] [Nonempty ι] in
lemma trace_of_hermitian_pair {A B : Matrix ι ι ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    tauA (A * B) = ((tauA (A * B)).re : ℂ) := by
  have h : conj (tauA (A * B)) = tauA (A * B) := by
    rw [tauA,map_mul,map_inv₀,map_natCast,← Complex.star_def,← trace_conjTranspose,
      conjTranspose_mul,hA,hB,trace_mul_comm]
  rw [Complex.re_eq_add_conj,h]
  ring

omit [Nonempty ι] in
lemma same_register {A B U : Matrix ι ι ℂ} (h : Uᴴ * A * U + Uᴴ * B * U = A + B)
    (ht : tauA (A * B) = 0) :
    tauA (U * B * Uᴴ * B) = tauA (B * B) - tauA (Uᴴ * A * U * B) := by
  have hp : Uᴴ * B * U = A + B - Uᴴ * A * U := by rw [← h,add_sub_cancel_left]
  have he : tauA (U * B * Uᴴ * B) = tauA (Uᴴ * B * U * B) := by
    rw [tauA,tauA,Matrix.mul_assoc (U * B),trace_mul_comm,Matrix.mul_assoc (Uᴴ * B)]
  rw [he,hp,Matrix.sub_mul,Matrix.add_mul,tauA_sub,tauA_add,ht,zero_add]

theorem register_split {Q : Matrix ι ι ℂ} (hh : Qᴴ = Q) (ht : trace Q = 0)
    {U : Matrix (ι × ι) (ι × ι) ℂ} (hu : Uᴴ * U = 1)
    (h : Uᴴ * auxHom ι ι Q * U + Uᴴ * siteHom ι ι Q * U = auxHom ι ι Q + siteHom ι ι Q) :
    let A := auxHom ι ι Q
    let B := siteHom ι ι Q
    let Δ := normalizedHS (Uᴴ * A * U - B) ^ 2 / 2
    tauA (Uᴴ * A * U * B) = ((normalizedHS Q ^ 2 - Δ : ℝ) : ℂ) ∧
      tauA (U * B * Uᴴ * B) = (Δ : ℂ) := by
  dsimp only
  have hB : (siteHom ι ι Q)ᴴ = siteHom ι ι Q := by rw [conjTranspose_siteHom,hh]
  have hA : (Uᴴ * auxHom ι ι Q * U)ᴴ = Uᴴ * auxHom ι ι Q * U := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_auxHom,hh,
      Matrix.mul_assoc]
  have hs : tauA (siteHom ι ι Q * siteHom ι ι Q) = ((normalizedHS Q ^ 2 : ℝ) : ℂ) := by
    rw [←map_mul,trace_site,normalizedHS_sq,hh]
    exact trace_of_hermitian_pair hh hh
  rw [same_register h (mixed_zero ht Q),hs,normalizedHS_sub_rev,normalizedHS_sub_sq,
    normalizedHS_conj (mul_eq_one_comm.mp hu),norm_auxiliary,norm_site,hA]
  have he := trace_of_hermitian_pair hA hB
  generalize tauA (Uᴴ * auxHom ι ι Q * U * siteHom ι ι Q) = t at *
  constructor <;> push_cast
  · linear_combination he
  · linear_combination -he

end Kpz.Profile.Cut.Contact
