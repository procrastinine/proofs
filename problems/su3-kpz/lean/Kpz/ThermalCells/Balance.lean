import Kpz.ThermalCells.Averaged

/-!
# A conserved charge at each microscopic position

The incoming and outgoing contributions of the two neighboring
bonds need agree only after summing all positions in a cell.
Their partial sums give currents on every microscopic cut.
-/

noncomputable section
open Finset Filter
open scoped InnerProductSpace Topology

namespace Kpz.ThermalTransport.Equilibrium

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Equilibrium H) {m : ℕ} [NeZero m]

open Offset

structure Balance (m : ℕ) where
  q : Fin m → H
  a : Fin m → H
  b : Fin m → H
  spin : ∀ i, q i ∈ E.core
  incoming : ∀ i, a i ∈ E.core
  outgoing : ∀ i, b i ∈ E.core
  equal : ∑ i, a i = ∑ i, b i
  equation : ∀ i t, HasDerivAt (fun s => E.U s (q i)) (E.U t (E.T (-1) (a i) - b i)) t

namespace Balance

variable {E} (B : E.Balance m)

def cut (i : Fin m) := E.T (-1) (∑ j ∈ Ioi i, B.a j) + ∑ j ∈ Iic i, B.b j

omit [NeZero m] in
lemma cut_mem (i : Fin m) : B.cut i ∈ E.core :=
  E.core.add_mem (E.shift _ _ (E.core.sum_mem fun j _ => B.incoming j))
    (E.core.sum_mem fun j _ => B.outgoing j)

lemma cut_last : B.cut (last m) = ∑ j, B.a j := by
  have hl : Ioi (last m) = ∅ := by
    ext j
    simp only [mem_Ioi,notMem_empty,iff_false,Fin.lt_def,last]
    omega
  have ht : Iic (last m) = univ := by
    ext j
    simp only [mem_Iic,mem_univ,iff_true,Fin.le_def,last]
    omega
  rw [cut,hl,ht,sum_empty,map_zero,zero_add,B.equal]

lemma difference (i : Fin m) :
    E.T (carry i (-1)) (B.cut (slot i (-1))) - B.cut i =
      E.T (-1) (B.a i) - B.b i := by
  rcases eq_or_ne i 0 with rfl|hn
  · have he : (univ : Finset (Fin m)) = insert (0 : Fin m) (Ioi (0 : Fin m)) := by
      ext j
      simp only [mem_univ,mem_insert,mem_Ioi,true_iff,Fin.lt_def,Fin.val_zero,Fin.ext_iff]
      omega
    have hl : Iic (0 : Fin m) = {0} := by ext j; simp
    rw [(previous_zero m).1,(previous_zero m).2,B.cut_last,cut,hl,sum_singleton,
      he,sum_insert (by simp),map_add]
    abel
  · have hi : 0 < i.val := Nat.pos_of_ne_zero (fun h => hn (Fin.ext h))
    have hp := previous i hi
    let j : Fin m := ⟨i.val-1,by omega⟩
    have he : Ioi j = insert i (Ioi i) := by
      ext p
      simp only [mem_Ioi,mem_insert,j,Fin.lt_def]
      omega
    have hl : Iic i = insert i (Iic j) := by
      ext p
      simp only [mem_Iic,mem_insert,j,Fin.le_def]
      omega
    have hn' : i ∉ Iic j := by simp only [mem_Iic,Fin.le_def,j]; omega
    rw [hp.1,hp.2,E.zero,cut,cut,he,hl,sum_insert (by simp),sum_insert hn',map_add]
    abel

theorem continuity (t : ℝ) :
    HasDerivAt (fun s => (E.induced m).U s (averaged B.q))
      ((E.induced m).T (-1) ((E.induced m).U t (averaged B.cut)) -
        (E.induced m).U t (averaged B.cut)) t := by
  rw [(E.induced m).commute,← map_sub]
  apply derivative_fibres
  intro i
  change HasDerivAt (fun s => E.U s (weight m • B.q i))
    (E.U t (E.T (carry i (-1)) (weight m • B.cut (slot i (-1))) - weight m • B.cut i)) t
  simp only [map_smul,← smul_sub,B.difference]
  exact (B.equation i t).const_smul _

/-- Realizing a single microscopic charge from the continuity
equations in one cell. -/
def charge (hp : 0 < (E.phi (∑ i, B.q i) (∑ i, B.q i) 0 0).re) : Charge (E.induced m) where
  q := averaged B.q
  j := averaged B.cut
  spin := E.averaged_mem B.spin
  current := E.averaged_mem B.cut_mem
  equation := B.continuity
  positive := by
    rw [(E.induced m).static_sum (E.averaged_mem B.spin),
      E.averaged_zero B.spin B.spin,← Complex.ofReal_natCast,Complex.div_ofReal_re]
    exact div_pos hp (Nat.cast_pos.mpr (NeZero.pos _))

theorem correlation (hp : 0 < (E.phi (∑ i, B.q i) (∑ i, B.q i) 0 0).re)
    (t : ℝ) (x : ℤ) :
    (B.charge hp).correlation.C t x =
      (∑ i, (⟪B.q i,E.T (carry i x) (E.U t (B.q (slot i x)))⟫_ℂ).re) / (m:ℝ) := by
  change (⟪averaged B.q,(E.induced m).T x ((E.induced m).U t (averaged B.q))⟫_ℂ).re = _
  rw [E.averaged_pair,← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.re_sum]

/-- The total current assigned to the cell where each interaction
starts. Moving the origin of a local term has no effect at momentum
zero. The coefficient of each contribution counts the cuts it crosses. -/
def totalCurrent := ∑ i, (i.val • B.a i + (m-i.val) • B.b i)

omit [NeZero m] [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma after_sum (a : Fin m → H) :
    (∑ i, ∑ j ∈ Ioi i, a j) = ∑ j, j.val • a j := by
  have he (i : Fin m) : Ioi i = univ.filter fun j => i < j := by ext; simp
  simp only [he,sum_filter]
  rw [sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sum_filter,show univ.filter (fun i => i < j) = Iio j by ext; simp,
    Finset.sum_const,Fin.card_Iio]

omit [NeZero m] [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma through_sum (b : Fin m → H) :
    (∑ i, ∑ j ∈ Iic i, b j) = ∑ j, (m-j.val) • b j := by
  have he (i : Fin m) : Iic i = univ.filter fun j => j ≤ i := by ext; simp
  simp only [he,sum_filter]
  rw [sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sum_filter,show univ.filter (fun i => j ≤ i) = Ici j by ext; simp,
    Finset.sum_const,Fin.card_Ici]

omit [NeZero m] in
theorem sum_cut : (∑ i, B.cut i) =
    E.T (-1) (∑ j, j.val • B.a j) + ∑ j, (m-j.val) • B.b j := by
  unfold cut
  rw [Finset.sum_add_distrib,← map_sum,after_sum,through_sum]

theorem total_pair (hp : 0 < (E.phi (∑ i, B.q i) (∑ i, B.q i) 0 0).re)
    (t : ℝ) : (E.induced m).phi (B.charge hp).j (B.charge hp).j 0 t =
      E.phi B.totalCurrent B.totalCurrent 0 t / m := by
  change (E.induced m).phi (averaged B.cut) (averaged B.cut) _ _ = _
  have ha := E.core.sum_mem (t:=univ) (f:=fun j => j.val • B.a j)
    (fun j _ => E.core.nsmul_mem (B.incoming j) _)
  have hb := E.core.sum_mem (t:=univ) (f:=fun j => (m-j.val) • B.b j)
    (fun j _ => E.core.nsmul_mem (B.outgoing j) _)
  rw [E.averaged_zero B.cut_mem B.cut_mem,B.sum_cut,totalCurrent,
    Finset.sum_add_distrib,E.phi_zero_translate ha hb]

theorem susceptibility (hp : 0 < (E.phi (∑ i, B.q i) (∑ i, B.q i) 0 0).re) :
    (B.charge hp).correlation.χ =
      (E.phi (∑ i, B.q i) (∑ i, B.q i) 0 0).re / (m:ℝ) := by
  rw [Charge.susceptibility,(E.induced m).static_sum (B.charge hp).spin]
  change ((E.induced m).phi (averaged B.q) (averaged B.q) _ _).re = _
  rw [E.averaged_zero B.spin B.spin,← Complex.ofReal_natCast,Complex.div_ofReal_re]

end Balance
end Kpz.ThermalTransport.Equilibrium
