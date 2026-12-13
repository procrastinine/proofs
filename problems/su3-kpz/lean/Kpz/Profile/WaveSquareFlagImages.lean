import Kpz.Profile.WaveSquareFullRanks

/-!
# Splitting the identity across overlapping flag intervals

The map at each grid point is the identity on one preceding
prefix and kills the complement of the other current prefix.
For the difference between two adjacent maps these identities
leave two intervals, one for the image and one for the adjoint
image.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

open Angular Angular.RankOne

variable {n m a b j l r : ℕ} {w : ℝ}

lemma screen_full (U : Group n) {hr : r ≤ n} (h : r = n) : screen U.val hr = 1 := by
  subst r
  change U.val * U.valᴴ = 1
  exact U.property.2

lemma screen_empty (U : Group n) {hr : r ≤ n} (h : r = 0) : screen U.val hr = 0 := by
  subst r
  ext i j
  simp only [screen,Matrix.mul_apply,Finset.univ_eq_empty,Finset.sum_empty,Matrix.zero_apply]

namespace Lattice

variable (P : Lattice n m w) {U V U' V' : Group n}

lemma E_frame (h : Regular U V) (i : Fin m) :
    ∃ Y : Matrix (Fin n) (Fin (grid w (i.val+1)-grid w (i.val-1))) ℂ,
      Inside (columns U.val (P.upper i)) (columns V.val (P.exclude i)) Y :=
  Transverse.inside h.direct (P.upper i) (P.exclude i) (P.grid_mono (by omega))

lemma E_planes (h : Regular U V) : Planes (P.E U V) where
  hermitian i := by
    obtain ⟨Y,hY⟩ := P.E_frame h i
    rw [E,hY.image,plane_star]
  idempotent i := by
    obtain ⟨Y,hY⟩ := P.E_frame h i
    rw [E,hY.image,plane_sq hY.unit]

lemma J_frame (h : Regular U V) (i : Fin (m+1)) :
    ∃ Y : Matrix (Fin n) (Fin (grid w i.val-grid w (i.val-1))) ℂ,
      Inside (columns U.val (P.now i)) (columns V.val (P.prior i)) Y :=
  Transverse.inside h.direct (P.now i) (P.prior i) (P.grid_mono (by omega))

lemma J_planes (h : Regular U V) : Planes (P.J U V) where
  hermitian i := by
    obtain ⟨Y,hY⟩ := P.J_frame h i
    rw [J,hY.image,plane_star]
  idempotent i := by
    obtain ⟨Y,hY⟩ := P.J_frame h i
    rw [J,hY.image,plane_sq hY.unit]

/-- The four restrictions defining a compatible interpolation. -/
structure Fits (U V : Group n) (j : Fin (m+1)) (R : Operator n) : Prop where
  image : screen U.val (P.now j) * R = R
  right : screen V.val (P.prior j) * R = screen V.val (P.prior j)
  left : R * screen U.val (P.prior j) = screen U.val (P.prior j)
  support : R * screen V.val (P.now j) = R

lemma fits (h : Regular U V) (j : Fin (m+1)) :
    P.Fits U V j (P.R₀ U V j + P.J U V j * P.B U V j) := by
  by_cases hm : j.val = m
  · have hh : grid w j.val = n := by rw [hm,P.grid_last]
    rw [R₀,ite_eq_left hm,B,ite_eq_left hm,Matrix.mul_zero,add_zero]
    constructor <;> simp [screen_full _ hh]
  have hji : grid w (j.val-1) ≤ grid w j.val := P.grid_mono (by omega)
  have ha : screen U.val (P.now j) * P.R₀ U V j = P.R₀ U V j := by
    rw [R₀,ite_eq_right hm]
    exact inverse_image (columns_iso (unit U) _) (columns_iso (unit V) _)
  have hb : screen V.val (P.prior j) * P.R₀ U V j = screen V.val (P.prior j) := by
    rw [R₀,ite_eq_right hm]
    exact inverse_recovers (columns_iso (unit V) _) (h.direct _ _ hji)
  have hc : P.R₀ U V j * screen U.val (P.now j) = screen U.val (P.now j) - P.J U V j := by
    rw [R₀,ite_eq_right hm]
    exact inverse_restrict _ (columns_iso (unit V) _)
  have hd : P.R₀ U V j * screen V.val (P.prior j) = P.R₀ U V j := by
    rw [R₀,ite_eq_right hm]
    exact inverse_support _ (columns_iso (unit V) _)
  have he : P.B U V j * screen U.val (P.prior j) = screen U.val (P.prior j) := by
    rw [B,ite_eq_right hm]
    exact inverse_lifts (columns_iso (unit U) _) (h.reverse _ _ hji)
  have hf : P.B U V j * screen V.val (P.now j) = P.B U V j := by
    rw [B,ite_eq_right hm]
    exact inverse_adjoint_support (columns_iso (unit V) _) (columns_iso (unit U) _)
  obtain ⟨Y,hY⟩ := P.J_frame h j
  have hg : screen U.val (P.now j) * P.J U V j = P.J U V j := by
    rw [J,hY.image]
    exact nested_plane hY.past
  have hh : screen V.val (P.prior j) * P.J U V j = 0 := by
    rw [J,hY.image]
    exact annihilates hY.future
  constructor
  · rw [Matrix.mul_add,ha,← Matrix.mul_assoc,hg]
  · rw [Matrix.mul_add,hb,← Matrix.mul_assoc,hh,Matrix.zero_mul,add_zero]
  · have hi := congrArg (· * screen U.val (P.prior j)) hc
    rw [Matrix.mul_assoc,nested_screen _ _ _ hji,Matrix.sub_mul,nested_screen _ _ _ hji] at hi
    rw [Matrix.add_mul,hi,Matrix.mul_assoc,he,sub_add_cancel]
  · have hi := congrArg (· * screen V.val (P.now j)) hd
    rw [Matrix.mul_assoc,nested_screen' _ _ _ hji,hd] at hi
    rw [Matrix.add_mul,←hi,Matrix.mul_assoc,hf]


variable {M N : Fin m → Operator n} {f : Fin m → ℂ}

lemma first (h : Regular U V) :
    (P.split U V U' V' M N f).R 0 = 0 := by
  have hh := (P.fits h 0).image
  have ht : grid w (0 : Fin (m+1)).val = 0 := by simp [grid]
  rw [screen_empty _ ht,Matrix.zero_mul] at hh
  exact hh.symm

lemma last (U V U' V' : Group n) (M N : Fin m → Operator n) (f : Fin m → ℂ) :
    (P.split U V U' V' M N f).R (Fin.last m) = 1 := by
  simp only [Split.R,split,R₀,B,Fin.val_last,ite_true,Matrix.mul_zero,add_zero]

lemma image (h : Regular U V) (i : Fin m) :
    P.E U V i * (P.split U V U' V' M N f).C i = (P.split U V U' V' M N f).C i := by
  let S := P.split U V U' V' M N f
  have hs : ∀ j, P.Fits U V j (S.R j) := P.fits h
  have hi := hs i.succ
  have hj := hs i.castSucc
  apply (P.E_range h i _).mpr
  constructor
  · have hu : grid w i.castSucc.val ≤ grid w (i.val+1) :=
      P.grid_mono (by simp)
    have hw : screen U.val (P.upper i) * S.R i.castSucc = S.R i.castSucc := by
      rw [← hj.image,← Matrix.mul_assoc,nested_screen _ _ _ hu,hj.image]
    change screen U.val (P.upper i) * (S.R i.succ - S.R i.castSucc) = _
    rw [Matrix.mul_sub,show screen U.val (P.upper i) * S.R i.succ = _ from hi.image,hw]
    rfl
  · have hu : grid w (i.val-1) ≤ grid w (i.succ.val-1) :=
      P.grid_mono (by simp)
    have hw := congrArg (screen V.val (P.exclude i) * ·) hi.right
    rw [← Matrix.mul_assoc,nested_screen' _ _ _ hu] at hw
    change screen V.val (P.exclude i) * (S.R i.succ - S.R i.castSucc) = _
    rw [Matrix.mul_sub,hw]
    exact sub_eq_zero.mpr hj.right.symm

lemma support (h : Regular U V) (i : Fin m) :
    (P.split U V U' V' M N f).C i * P.E V U i = (P.split U V U' V' M N f).C i := by
  let S := P.split U V U' V' M N f
  have hs : ∀ j, P.Fits U V j (S.R j) := P.fits h
  have hi := hs i.succ
  have hj := hs i.castSucc
  rw [← conjTranspose_inj,conjTranspose_mul,(P.E_planes h.flip).hermitian]
  apply (P.E_range h.flip i _).mpr
  constructor
  · have hu : grid w i.castSucc.val ≤ grid w (i.val+1) := P.grid_mono (by simp)
    have hw : S.R i.castSucc * screen V.val (P.upper i) = S.R i.castSucc := by
      rw [← hj.support,Matrix.mul_assoc,nested_screen' _ _ _ hu,hj.support]
    rw [← screen_adjoint V (P.upper i),← conjTranspose_mul,conjTranspose_inj]
    change (S.R i.succ - S.R i.castSucc) * screen V.val (P.upper i) = _
    rw [Matrix.sub_mul,show S.R i.succ * screen V.val (P.upper i) = _ from hi.support,hw]
    rfl
  · have hu : grid w (i.val-1) ≤ grid w (i.succ.val-1) := P.grid_mono (by simp)
    have hw := congrArg (· * screen U.val (P.exclude i)) hi.left
    rw [Matrix.mul_assoc,nested_screen _ _ _ hu] at hw
    rw [← screen_adjoint U (P.exclude i),← conjTranspose_mul,conjTranspose_eq_zero]
    change (S.R i.succ - S.R i.castSucc) * screen U.val (P.exclude i) = _
    rw [Matrix.sub_mul,hw]
    exact sub_eq_zero.mpr hj.left.symm


end Lattice

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
