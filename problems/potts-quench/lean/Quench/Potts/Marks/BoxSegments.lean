module

public import Quench.Potts.Marks.BoxMirror
public import Quench.Potts.Marks.BoxMoment

/-!
# Pairing two parallel segments in a square patch

Each pair of endpoints contributes a centred equality indicator.
The resulting mark has nonnegative Fourier coefficients, even after
averaging over reflections of the patch.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus.BoxMark

open Heat
open FK (PositiveFourier)
variable {C : Type*} [Fintype C] [DecidableEq C] {n m j h t p : ℕ}

def segmentPair (x y : Fin h → C) := intervalMean h fun i =>
  intervalMean h fun k => (q C * δ (x i) (y k) - 1)/(q C-1)

def segments (t p h : ℕ) [NeZero j] (z : ArrayAt C j j) :=
  segmentPair (fun i : Fin h => z (Fin.ofNat j i.val) 0)
    (fun k => z (Fin.ofNat j (t+k.val)) (Fin.ofNat j p))

variable [NeZero j]

theorem segments_neutral (g : Equiv.Perm C) :
    (mirror (segments (C:=C) (j:=j) t p h)).neutral g := by
  apply mirror_neutral
  intro z
  simp [segments,segmentPair,δ]

theorem segments_positive [AddCommGroup C] (hq : 1 < q C) :
    PositiveFourier (mirror (segments (C:=C) (j:=j) t p h)).read := by
  let φ : ArrayAt C j j →+ (Fin j × Fin j → C) :=
    ⟨⟨fun z a => z a.1 a.2,rfl⟩,fun _ _ => rfl⟩
  apply mirror_positive
  unfold segments segmentPair
  exact interval_positive fun i => interval_positive fun k =>
    (PositiveFourier.difference ((Fin.ofNat j i.val,0),
      (Fin.ofNat j (t+k.val), Fin.ofNat j p)) hq).pull φ

variable [NeZero n] [NeZero m]

theorem segments_frame (hj : t+h ≤ j) (hp : p < j) (x : ArrayAt C n m) :
    segments t p h (frame j x) =
      segmentPair (fun i : Fin h => x (Fin.ofNat m i.val) 0)
        (fun k => x (Fin.ofNat m (t+k.val)) (Fin.ofNat n p)) := by
  have ha (a : ℕ) (hu : a < j) : (Fin.ofNat j a).val = a := Nat.mod_eq_of_lt hu
  unfold segments
  refine congrArg₂ segmentPair (funext fun i => ?_) (funext fun k => ?_)
  · simp only [frame,ha i.val (by omega),Fin.val_zero]
    rfl
  simp only [frame,ha (t+k.val) (by omega),ha p hp]

variable {l : ℝ}

omit [NeZero j] in
theorem segment_translate (P : Bulk l) (h b : ℕ) (r : Fin m) (a : Fin n) :
    (∑ x : ArrayAt C n m, weight (scale P) (bond l) x *
      (columnSquare fun i : Fin h => x (r+Fin.ofNat m i.val) a)^b) =
      ∑ x : ArrayAt C n m, weight (scale P) (bond l) x *
        (columnSquare fun i : Fin h => x (Fin.ofNat m i.val) 0)^b := by
  refine Fintype.sum_equiv (translate r a) _ _ fun x => ?_
  rw [weight_translate]
  change _ = _ * (columnSquare fun i : Fin h => x (r+Fin.ofNat m i.val) (a+0))^b
  simp only [add_zero]

theorem column_patch (P : Bulk l) (b : ℕ) :
    (columnMoment C j b).first P n m =
      ∑ x : ArrayAt C n m, weight (scale P) (bond l) x *
        (columnSquare fun i : Fin j => x (Fin.ofNat m i.val) 0)^b := by
  simp only [first,atSite_zero,columnMoment,frame,← mul_intervalMean,← intervalMean_sum]
  refine Eq.trans ?_ (intervalMean_const (j:=j) _)
  refine intervalMean_ext fun a => ?_
  simpa only [zero_add] using segment_translate (C:=C) P j b (0:Fin m) (Fin.ofNat n a.val)

end Quench.Potts.SpinTorus.BoxMark
