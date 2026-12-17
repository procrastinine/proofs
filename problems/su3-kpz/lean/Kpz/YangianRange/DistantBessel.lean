import Kpz.YangianRange.DistantTrace
import Kpz.YangianEnergy.SectorTrace

/-!
# A repeated two-probe coefficient under sublinear growth

A fixed probe is paired successively with one traceless spin in
a disjoint interval. This gives an orthogonal family for the
normalized trace. If the coefficient is the same at every site,
a vanishing lower limit per site forces it to vanish.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

open SpinTrace

variable {p : ℕ} {Y : One d} {C : ℝ} {z : ℂ}

omit [NeZero d] in
private lemma scaled_ms (w : ℂ) (P : Obs d L) :
    ms (w • P) = ‖w‖^2 * ms P := by
  have e : ntr ((w • P)ᴴ * (w • P)) = (↑(‖w‖^2 * ms P) : ℂ) := by
    rw [conjTranspose_smul,smul_mul_assoc,mul_smul_comm,ntr_smul,ntr_smul,ntr_ms,
      ← mul_assoc,Complex.star_def,mul_comm (starRingEnd ℂ _) _,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.ofReal_mul]
  rw [ms,e,Complex.ofReal_re]

omit [NeZero d] in
private lemma family_lower (D : Obs d L) (P : Fin n → Obs d L)
    (ho : ∀ i j, i ≠ j → ntr ((P i)ᴴ * P j) = 0)
    (hc : ∀ i, ms (P i) = C) (hC : 0 ≤ C)
    (hz : ∀ i, ntr ((P i)ᴴ * D) = z) :
    (n:ℝ) * (‖z‖^2 / (C+1)) ≤ ms D := by
  let A := ∑ i, P i
  have ha : ms A = (n:ℝ) * C := by
    rw [show A = _ from rfl,ms_sum _ _ (fun i _ j _ => ho i j)]
    simp [hc]
  have hb : ntr (Aᴴ * D) = (n:ℂ) * z := by
    rw [show A = _ from rfl,conjTranspose_sum,Finset.sum_mul,ntr_sum]
    simp [hz]
  have he : (ntr ((z • A)ᴴ * ((↑(C+1):ℂ) • D))).re = ‖z‖^2 * n * (C+1) := by
    rw [conjTranspose_smul,smul_mul_assoc,mul_smul_comm,ntr_smul,ntr_smul,hb,
      Complex.star_def,show starRingEnd ℂ z * (↑(C+1) * (↑n * z)) =
        (starRingEnd ℂ z * z) * ↑n * ↑(C+1) by ring,
      mul_comm (starRingEnd ℂ _) _,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_natCast,
      ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]
  have ht := ms_nonneg (z • A - (↑(C+1):ℂ) • D)
  rw [ms_sub,he,scaled_ms,scaled_ms,ha,Complex.norm_real,Real.norm_eq_abs,sq_abs] at ht
  have hp : 0 < C+1 := by positivity
  rw [← mul_div_assoc,div_le_iff₀ hp]
  apply le_of_mul_le_mul_right _ hp
  nlinarith only [ht,mul_nonneg (sq_nonneg ‖z‖) (Nat.cast_nonneg (α:=ℝ) n)]

private lemma probe_pair {X : Obs d L} {i j : Fin L}
    (h : (Before p X ∧ p ≤ i.val ∧ p ≤ j.val) ∨ (After p X ∧ i.val < p ∧ j.val < p)) :
    ntr (((X * loc i Y)ᴴ)ᴴ * (X * loc j Y)ᴴ) =
      ntr (Xᴴ * X) * ntr ((loc j Y)ᴴ * loc i Y) := by
  rw [conjTranspose_conjTranspose,conjTranspose_mul,← mul_assoc,
    ntr_mul_comm _ Xᴴ,← mul_assoc,← mul_assoc,mul_assoc (Xᴴ * X),ntr_mul_comm ((loc j Y)ᴴ)]
  rcases h with ⟨hx,hi,hj⟩ | ⟨hx,hi,hj⟩
  · exact ntr_separate (hx.adjoint.mul hx)
      (((loc_after i Y).weaken hi).mul ((loc_after j Y).weaken hj).adjoint)
  rw [ntr_mul_comm,mul_comm]
  exact ntr_separate (((loc_before i Y).weaken hi).mul ((loc_before j Y).weaken hj).adjoint)
    (hx.adjoint.mul hx)


theorem repeated_zero {D X : ∀ L, Obs d L} (hs : Small (fun L => ms (D L)))
    (hy : ntr Y = 0) (hC : 0 ≤ C)
    (h : ∀ᶠ L in atTop, ms (X L) = C ∧ (Before p (X L) ∨ After (L-r) (X L)) ∧
      ∀ i : Fin L, p ≤ i.val → i.val + r < L → ntr (X L * loc i Y * D L) = z) :
    z = 0 := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  have hc : 0 < C * ms Y + 1 := add_pos_of_nonneg_of_pos
    (mul_nonneg hC (ms_nonneg _)) one_pos
  have he := hs.coeff_zero (p+r+k) (c := ‖z‖^2 / (C * ms Y + 1)) (by positivity)
  suffices ‖z‖^2 / (C * ms Y + 1) = 0 by
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp this).resolve_right hc.ne'))
  apply he
  intro n
  let L := n + (p+r+k)
  obtain ⟨hX,hx,hz⟩ := hk L (by dsimp [L]; omega)
  let s (i : Fin n) : Fin L := ⟨p+i.val,by dsimp [L]; omega⟩
  let P (i : Fin n) := (X L * loc (s i) Y)ᴴ
  have hp (i j : Fin n) : ntr ((P i)ᴴ * P j) =
      ntr ((X L)ᴴ * X L) * ntr ((loc (s j) Y)ᴴ * loc (s i) Y) := by
    rcases hx with hx | hx
    · exact probe_pair (p:=p) (.inl ⟨hx,by dsimp [s]; omega,by dsimp [s]; omega⟩)
    exact probe_pair (p:=L-r) (.inr ⟨hx,by dsimp [s,L]; omega,by dsimp [s,L]; omega⟩)
  apply family_lower (D L) P _ _ (mul_nonneg hC (ms_nonneg _))
  · intro i
    rw [show P i = _ from rfl,conjTranspose_conjTranspose]
    exact hz _ (by dsimp [s]; omega) (by dsimp [s,L]; omega)
  · intro i j hij
    have hne : s j ≠ s i := fun h => hij (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h.symm)))
    rw [hp,loc_orth hne hy,mul_zero]
  intro i
  rw [ms,hp,ntr_ms,ntr_ms,hX,ms_loc,← Complex.ofReal_mul,Complex.ofReal_re]

end Kpz.Yangian.Range
