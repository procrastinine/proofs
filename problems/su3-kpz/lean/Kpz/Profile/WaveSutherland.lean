import Kpz.Profile.WaveWindow
import Kpz.LaxFamily.WedgeDual

/-!
# Real rectangular rows commute with the physical evolution

The entries of a rectangular Lax matrix satisfy the transposed
matrix-unit brackets, which persist under scalar shifts. Taking matrix
elements in two physical sites turns these brackets into the Sutherland
relation for the swap bond. The infinite-volume commutation theorem for
a Sutherland gate then applies.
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


variable {ι : Type} [Fintype ι] [DecidableEq ι] {a s : ℕ}

section Entries

variable {V : Type} [Fintype V] [DecidableEq V]
  (M : Matrix (ι × V × V) (ι × V × V) ℂ)
  (L : Matrix V V (Matrix ι ι ℂ)) (x y : ι) (i j k l : V)

lemma swap_left_entry :
    (emb23 (ι := ι) (κ := V) swapM * M) (x,i,j) (y,k,l) = M (x,j,i) (y,k,l) := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,emb23_apply,swapM,ite_and]

lemma swap_right_entry :
    (M * emb23 (ι := ι) (κ := V) swapM) (x,i,j) (y,k,l) = M (x,i,j) (y,l,k) := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,emb23_apply,swapM,ite_and]

lemma lax_pair_entry :
    (emb13 (κ := V) (flatten L) * emb12 (κ' := V) (flatten L)) (x,i,j) (y,k,l) =
      (L j l * L i k) x y := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,emb13_apply,emb12_apply,flatten_apply]

lemma bracket_sutherland (hb : Brackets L L) :
    let X := flatten (Complex.I • L)
    Complex.I • (emb23 swapM * (emb13 (κ := V) X * emb12 X) -
      (emb13 X * emb12 X) * emb23 swapM) = emb12 X - emb13 X := by
  dsimp only
  ext ⟨x,i,j⟩ ⟨y,k,l⟩
  rw [Matrix.smul_apply,Matrix.sub_apply,swap_left_entry,swap_right_entry,
    lax_pair_entry,lax_pair_entry,Matrix.sub_apply,emb12_apply,emb13_apply,
    flatten_apply,flatten_apply]
  simp only [Matrix.smul_apply,smul_mul_smul_comm,Complex.I_mul_I,smul_eq_mul,neg_one_mul]
  have he := congrArg (fun A => A x y) (hb i l j k)
  simp only [Matrix.sub_apply] at he
  rw [show -(L i l * L j k) x y - -(L j k * L i l) x y =
    -((L i l * L j k) x y - (L j k * L i l) x y) by ring,he]
  split_ifs <;> simp
  ring

end Entries

variable [Nonempty ι]

lemma fixedData_sutherland (R : RectangleModule ι d a s) (hS : IsDefiningSU S)
    (hP : S.h = swapM) (ha : a ≤ d) : (fixedData R hS ha).R2 := by
  intro m _ u
  let L := R.centered - (Complex.I * (u : ℂ)) • 1
  have he : (fixedData R hS ha).L m u = flatten (Complex.I • L) := by
    change (u : ℂ) • (1 : Matrix (ι × Fin d) (ι × Fin d) ℂ) +
      Complex.I • Zof (R.aux S hS ha) 2 ((a:ℝ) * s / d - (s - (a:ℝ))/2) = _
    rw [R.zof,map_smul]
    unfold L
    rw [map_sub,map_smul,map_one,smul_sub,smul_smul,← mul_assoc,Complex.I_mul_I]
    module
  rw [hP,he]
  exact bracket_sutherland L ((R.evaluation ha).bracket.shift _)

theorem realGate_sutherland (R : RectangleModule ι d a s) (hS : IsDefiningSU S)
    (hP : S.h = swapM) (ha : a ≤ d) (ha₁ : 1 ≤ a) (u : ℝ) :
    SuthGate (R.realGate S hS ha ha₁ u) (swapBond d) := by
  have h := suthGate_lax (fixedData R hS ha) (fixedData_real R hS ha ha₁)
    (fixedData_sutherland R hS hP ha) le_rfl u
  obtain ⟨P,w,hη,hrel⟩ := h.sutherland
  refine ⟨⟨P,w,?_,hrel⟩,h.real_part,h.site_trace⟩
  rw [← hη,swapBond_h]
  change _ = toCfg S.h
  rw [hP,toCfg_swapM]

theorem rectangular_time (hS : IsDefiningSU S) (hP : S.h = swapM)
    (i : RowIndex d) (u t : ℝ) :
    Commute (rectangularRows S hS i u) (U t) := by
  have h := realGate_sutherland (exteriorRectangle (row_height i) (i.2+1))
    hS hP (row_height i) (Nat.succ_pos _) u
  exact ContinuousLinearMap.ext ((Gate.Trow_U _ _ h.telescopes t))

end Kpz.Profile.Cut
