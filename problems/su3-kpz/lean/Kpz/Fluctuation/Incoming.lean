import Kpz.Fluctuation.ColourSwap

/-!
# Loss of dependence on an incoming spin

For a rectangular row two copies of the incoming spin can be placed
in the same matrix algebra. They need not commute. After a common
interaction with a fresh site their squared distance shrinks by at
least a fixed multiple of its square.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]

omit [Nonempty α] in
lemma ms_aux (X : Mat α) : ms (auxHom α (Fin d) X) = ms X := by
  rw [ms,conjTranspose_auxHom,← map_mul,← trace_right,ptrS_auxHom,ms]

omit [Nonempty α] in
lemma ms_aux_sub (X : Mat α) (Y : Pair α d) {r : ℝ} (he : ptrS Y = (r:ℂ) • X) :
    ms (auxHom α (Fin d) X - Y) = (1-2*r)*ms X + ms Y := by
  rw [ms_sub,ms_aux,conjTranspose_auxHom,← trace_right,aux_mul_ptrS,he,Matrix.mul_smul,
    ntr_smul,Complex.re_ofReal_mul]
  unfold ms; ring

omit [Nonempty α] in
lemma ms_scale (z : ℂ) (X : Mat α) : ms (z • X) = ‖z‖^2 * ms X := by
  rw [ms,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,ntr_smul,ntr_smul,
    ← mul_assoc,Complex.star_def,mul_comm (conj z),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.re_ofReal_mul,ms]

omit [Nonempty α] in
lemma ms_entries (X : Pair α d) :
    d * ms X = ∑ i, ∑ j, ms (ent X i j) := by
  have h {ι : Type} [Fintype ι] [DecidableEq ι] (Y : Mat ι) :
      ms Y = (Fintype.card ι:ℝ)⁻¹ * hs Y := by
    rw [ms,ntr,trace_star_self,← Complex.ofReal_natCast,← Complex.ofReal_inv,
      Complex.re_ofReal_mul,Complex.ofReal_re]
  simp only [h,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_inv,hs_entries,
    ← Finset.mul_sum]
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [← mul_assoc,mul_comm _ (d:ℝ)⁻¹,← mul_assoc,mul_inv_cancel₀ hd,one_mul]

abbrev Colours (α : Type) (d : ℕ) := Fin d → Fin d → Mat α

def separation (X Y : Colours α d) :=
  ∑ i, ∑ j, ms (X i j - Y i j)

omit [Nonempty α] [NeZero d] in
lemma separation_nonneg (X Y : Colours α d) : 0 ≤ separation X Y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => ms_nonneg _

/-- The scalar part and coefficient of the gate are the same for the
two copies of a register. -/
structure Matched (U V : Gate α d) (X Y : Colours α d) (z : ℂ) : Prop where
  entries : ∀ i j, ent (U.R-V.R) i j = z • (X j i - Y j i)
  mean : ∀ i j, ptrS (output U i j - output V i j) = ((‖z‖^2:ℝ):ℂ) • (X i j - Y i j)

variable {U V : Gate α d} {X Y : Colours α d} {z : ℂ}

omit [Nonempty α] in
theorem Matched.square (h : Matched U V X Y z) :
    d * ms (U.R-V.R) = ‖z‖^2 * separation X Y := by
  rw [ms_entries,separation,sum_comm]
  simp_rw [h.entries,ms_scale,← Finset.mul_sum]

def update (U : Gate α d) (X : Colours α d) : Colours (α × Fin d) d := fun i j =>
  auxHom α (Fin d) (X i j) + siteHom α (Fin d) (eu i j) - output U i j

theorem Matched.decrease (h : Matched U V X Y z) :
    separation (update U X) (update V Y) + ‖z‖^4/(2*d)*separation X Y^2 ≤ separation X Y := by
  have he (i j : Fin d) : update U X i j - update V Y i j =
      auxHom α (Fin d) (X i j-Y i j) - (output U i j - output V i j) := by
    rw [update,update,map_sub]
    abel
  have hm : separation (update U X) (update V Y) = (1-2*‖z‖^2)*separation X Y +
      ∑ i, ∑ j, ms (output U i j - output V i j) := by
    simp only [separation,he,ms_aux_sub _ _ (h.mean _ _),sum_add_distrib,← Finset.mul_sum]
  rw [hm]
  refine (add_le_add_left (add_le_add_right (output_le U V) _) _).trans ?_
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  rw [show ms (U.R-V.R) = ‖z‖^2 * separation X Y / d from
    (eq_div_iff hd.ne').mpr ((mul_comm _ _).trans h.square)]
  exact le_of_eq (by field_simp; ring)

end Kpz.Fluctuation
