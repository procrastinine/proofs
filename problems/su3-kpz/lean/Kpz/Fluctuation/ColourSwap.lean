import Kpz.Yangian.Tracial
import Kpz.Rows.Entries
import Kpz.Profile.ScatterChargeKernel

/-!
# Comparison of two colour rotations on the same site

Summing over a basis of physical matrix units gives the squared
distance between the output colours of two gates. The answer is
determined by a partial trace of the relative unitary.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]

abbrev Mat (ι : Type) := Matrix ι ι ℂ
abbrev Pair (α : Type) (d : ℕ) := Mat (α × Fin d)

omit [NeZero d] [Nonempty α] in
lemma trace_right (X : Pair α d) : ntr (ptrS X) = ntr X := by
  rw [ntr,ntr,trace_ptrS,Fintype.card_prod,Nat.cast_mul,mul_inv,mul_assoc]

omit [NeZero d] [Nonempty α] in
lemma colour_entry (X : Pair α d) (i j a b : Fin d) :
    ent (siteHom α (Fin d) (eu i j) * X * siteHom α (Fin d) (eu j i)) a b =
      if i = a ∧ i = b then ent X j j else 0 := by
  simp only [ent_mul,ent_site,eu_apply,ite_smul,one_smul,zero_smul,ite_mul,
    mul_ite,zero_mul,mul_zero]
  by_cases hi : i = a
  · by_cases hj : i = b
    · subst a; subst b; simp
    · simp [hj]
  simp [hi]

omit [Nonempty α] in
lemma colour_sum (X : Pair α d) :
    (∑ i, ∑ j, siteHom α (Fin d) (eu i j) * X * siteHom α (Fin d) (eu j i)) =
      (d:ℂ) • auxHom α (Fin d) (ptrS X) := by
  apply ext_ent
  intro a b
  have he {ι : Type} [Fintype ι] (f : ι → Pair α d) :
      ent (∑ i, f i) a b = ∑ i, ent (f i) a b := by
    ext p q
    simp only [ent_apply,Matrix.sum_apply]
  simp_rw [he,colour_entry]
  rw [ent_smul,ent_aux,ptrS_eq_sum,Fintype.card_fin]
  by_cases h : a = b
  · subst b
    simp [smul_smul,NeZero.ne d]
  · have hf (i : Fin d) : ¬ (i = a ∧ i = b) := fun h' => h (h'.1.symm.trans h'.2)
    simp [hf,h]

def output (U : Gate α d) (i j : Fin d) :=
  U.Rᴴ * siteHom α (Fin d) (eu i j) * U.R

omit [Nonempty α] [NeZero d] in
lemma output_star (U : Gate α d) (i j : Fin d) :
    (output U i j)ᴴ = output U j i := by
  rw [output,output,conjTranspose_mul,conjTranspose_mul,conjTranspose_siteHom,
    conjTranspose_eu,conjTranspose_conjTranspose,mul_assoc]

omit [Nonempty α] [NeZero d] in
lemma pair_output (U V : Gate α d) (i j : Fin d) :
    ntr ((output U i j)ᴴ * output V i j) =
      ntr (siteHom α (Fin d) (eu j i) * (U.R*V.Rᴴ) *
        siteHom α (Fin d) (eu i j) * (U.R*V.Rᴴ)ᴴ) := by
  rw [output_star,output,output,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [ntr_mul_comm U.Rᴴ]
  simp only [Matrix.mul_assoc]

omit [Nonempty α] in
lemma overlap_output (U V : Gate α d) :
    (∑ i, ∑ j, (ntr ((output U i j)ᴴ * output V i j)).re) =
      d * ms (ptrS (U.R*V.Rᴴ)) := by
  simp_rw [pair_output,← Complex.re_sum,← ntr_sum,← Finset.sum_mul]
  rw [sum_comm,colour_sum,Matrix.smul_mul,ntr_smul,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  rw [← trace_right,aux_mul_ptrS,← ptrS_star,ntr_mul_comm,ms]

omit [Nonempty α] in
lemma trace_identity : ptrS (1 : Pair α d) = 1 := by
  simpa only [map_one] using ptrS_auxHom (β:=Fin d) (1 : Mat α)

lemma output_energy (U : Gate α d) : (∑ i, ∑ j, ms (output U i j)) = d := by
  have h := overlap_output U U
  rw [U.unit_right,trace_identity,ms,conjTranspose_one,one_mul,ntr_one,Complex.one_re,mul_one] at h
  exact h

theorem output_difference (U V : Gate α d) :
    (∑ i, ∑ j, ms (output U i j - output V i j)) =
      2*d*(1-ms (ptrS (U.R*V.Rᴴ))) := by
  simp_rw [ms_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [output_energy,output_energy,overlap_output]
  ring

lemma trace_square (X : Mat α) : (ntr X).re^2 ≤ ms X := by
  let r := (ntr X).re
  have hh : ms ((r:ℂ) • (1 : Mat α)) = r^2 := by
    rw [ms,conjTranspose_smul,conjTranspose_one,Complex.star_def,Complex.conj_ofReal,
      Matrix.smul_mul,one_mul,ntr_smul,ntr_smul,ntr_one,mul_one,← Complex.ofReal_mul,
      Complex.ofReal_re,sq]
  have h := ms_nonneg ((r:ℂ) • (1 : Mat α) - X)
  rw [ms_sub,hh,conjTranspose_smul,conjTranspose_one,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,one_mul,ntr_smul,Complex.re_ofReal_mul] at h
  dsimp [r] at h
  linarith

lemma trace_distance (U V : Gate α d) :
    (ntr (ptrS (U.R * V.Rᴴ))).re = 1 - ms (U.R - V.R)/2 := by
  rw [trace_right,ntr_mul_comm,ms_sub,ms,ms,U.unit_left,V.unit_left,ntr_one,Complex.one_re]
  have h : (ntr (V.Rᴴ * U.R)).re = (ntr (U.Rᴴ * V.R)).re := by
    rw [← conjTranspose_conjTranspose V.R,← conjTranspose_mul,ntr_conjTranspose,
      Complex.star_def,Complex.conj_re]
    simp
  linarith

/-- A common site adds strictly less than the linear cost of the
difference of the gates, by a term quadratic in the squared distance. -/
theorem output_le (U V : Gate α d) :
    (∑ i, ∑ j, ms (output U i j - output V i j)) ≤
      2*d*(ms (U.R-V.R) - ms (U.R-V.R)^2/4) := by
  rw [output_difference]
  have h := trace_square (ptrS (U.R * V.Rᴴ))
  rw [trace_distance] at h
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Kpz.Fluctuation
