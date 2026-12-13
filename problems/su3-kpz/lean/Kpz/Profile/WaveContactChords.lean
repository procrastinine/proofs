import Kpz.Profile.WaveContactModel

/-!
# Uniform chords in width and in height

The common multiplier comparison for rectangular rows gives two
different scales. A change of one in the width costs order d log s,
whereas a change of one in the height costs order s²/d.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


namespace JointRows
namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation)


variable [IsMarkovKernel κ]



theorem width_chord (i : RowIndex d) (m : ℕ) (hs : d ≤ i.2+1)
    (hm : i.2 ≤ m) (hm' : m ≤ i.2+1) (u v : ℝ) :
    ∀ᵐ k ∂brillouin, Integrable (fun z => ‖A.F (k,z) i u - A.F (k,z) (i.1,m) v‖^2) (κ k) ∧
      (∫ z, ‖A.F (k,z) i u - A.F (k,z) (i.1,m) v‖^2 ∂κ k) ≤
        800000*d*Dk k^2*((i.2:ℝ)+1+max |u| |v|)^2*log (2*((i.2:ℝ)+1))*
          ((m:ℝ)-i.2+|u-v|)^2 := by
  have hl : 1/2 ≤ log (2*(↑(i.2+1):ℝ)) := by
    have hp : (1:ℝ) ≤ ↑(i.2+1) := by exact_mod_cast Nat.succ_pos _
    linarith [(Angle.log_scale hp).1]
  have hb : 64*d ≤ 1600*d*log (2*(↑(i.2+1):ℝ)) := by
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) d),
      Nat.cast_nonneg (α:=ℝ) d]
  have h := Contact.width_change S hS (exteriorRectangle (row_height i) (i.2+1))
    (exteriorRectangle (row_height i) (m+1)) (Nat.succ_pos _) (row_height_lt i)
    hs (by omega) (by omega) J.hermitian J.traceless J.normalized_square u v
  have he := A.row_distance i (i.1,m) u v (by dsimp; omega)
    (by dsimp; have := row_height_lt i; omega) hb (by
      rw [add_sub_add_right_eq_sub]; exact h)
  simp only [Nat.cast_succ,add_sub_add_right_eq_sub] at he
  filter_upwards [he] with k hk
  exact ⟨hk.1,hk.2.trans_eq (by ring)⟩

theorem height_chord (i : RowIndex d) (j : Fin (d-1)) (hs : d ≤ i.2+1)
    (hj : i.1.val+1 = j.val) (u : ℝ) :
    ∀ᵐ k ∂brillouin, Integrable (fun z => ‖A.F (k,z) i u - A.F (k,z) (j,i.2) u‖^2) (κ k) ∧
      (∫ z, ‖A.F (k,z) i u - A.F (k,z) (j,i.2) u‖^2 ∂κ k) ≤
        80000/d*Dk k^2*((i.2:ℝ)+1)^2*((i.2:ℝ)+1+|u|)^2 := by
  rcases j with ⟨j,hj'⟩
  dsimp only at hj
  subst j
  have ha : i.1.val+1+1 < d := by omega
  have hd : (0:ℝ)<d := Nat.cast_pos.mpr (NeZero.pos d)
  have hb : 64*d ≤ 160*(↑(i.2+1):ℝ)^2/d := by
    rw [le_div_iff₀ hd]
    nlinarith [show (d:ℝ) ≤ ↑(i.2+1) by exact_mod_cast hs]
  have h := Contact.height_change S hS (exteriorRectangle (row_height i) (i.2+1))
    (exteriorRectangle ha.le (i.2+1)) (Nat.succ_pos _) (row_height_lt i) ha hs
    J.hermitian J.traceless J.normalized_square u
  let j : Fin (d-1) := ⟨i.1.val+1,hj'⟩
  have hδ : (↑(i.2+1):ℝ)+↑(j.val+1)-(↑(i.2+1)+↑(i.1.val+1))+|u-u| = 1 := by
    simp [j]
  have he := A.row_distance i (j,i.2) u u (by dsimp [j]; omega)
    (by dsimp [j]; omega) hb (by rw [hδ,one_pow,mul_one]; exact h)
  simp only [hδ,max_self,one_pow,mul_one] at he
  simp only [Nat.cast_succ] at he
  filter_upwards [he] with k hk
  exact ⟨hk.1,hk.2.trans_eq (by ring)⟩

end Continuation
end JointRows
end Kpz.Profile.Cut
