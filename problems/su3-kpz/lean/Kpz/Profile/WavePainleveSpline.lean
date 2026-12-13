module

public import Kpz.Profile.WavePainleveGlue
public import Kpz.Profile.WavePainleveTable

/-!
# A single twice differentiable approximation

Endpoint jets in the integer table are given in the local coordinate.
The factors four and sixteen in the first and second derivatives are the
same for every piece, so matching the local jets gives global derivatives.
-/

@[expose] public section

noncomputable section

open Set Polynomial

namespace Kpz.Profile.Painleve

def knot (c : ℤ) : ℝ := (c-1:ℝ)/4

lemma local_interval {c : ℤ} {s : ℝ} (hs : s ∈ Icc (knot c) (knot (c+2))) :
    |localTime c s| ≤ 1 := by
  simp only [mem_Icc,knot,Int.cast_add,Int.cast_ofNat] at hs
  unfold localTime
  exact abs_le.mpr (by constructor <;> linarith only [hs.1,hs.2])

structure State where
  q : ℝ
  v : ℝ
  a : ℝ

def atJet (j : Jet) : State :=
  ⟨(j.val:ℝ)/unitScale,4*(j.vel:ℝ)/unitScale,16*(j.acc:ℝ)/unitScale⟩

def piece (c : ℤ) (p : List ℤ) (s : ℝ) : State :=
  ⟨value c p s, slope c p s, accel c p s⟩

private lemma cast_eval (p : ℤ[X]) (t : ℤ) :
    aeval (t:ℝ) p = ((p.eval t : ℤ) : ℝ) := by
  rw [aeval_def]
  exact eval₂_at_apply (Int.castRingHom ℝ) t

lemma piece_knot (c : ℤ) (p : List ℤ) (s : ℝ) (t : ℤ) (h : localTime c s = t) :
    piece c p s = atJet (jet t p) := by
  simp only [piece,value,slope,accel,h,jet_eval,atJet,cast_eval]

def spline (c : ℤ) : List Seed → ℝ → State
  | [] => fun _ => atJet ⟨0,0,0⟩
  | u :: us => splice (knot (c+2)) (piece c (u.coefficients c (joint us)))
      (spline (c+2) us)

structure Correct (f : ℝ → State) (l h : ℝ) : Prop where
  first : DerivOn l h f State.q State.v
  second : DerivOn l h f State.v State.a
  residual : ∀ s ∈ Icc l h, |(f s).a - s * (f s).q - 2*(f s).q^3| ≤ 1/10^74
  safe : ∀ s ∈ Icc l h, Safe s (f s).q

lemma Correct.join {f g : ℝ → State} {l m h : ℝ}
    (hf : Correct f l m) (hg : Correct g m h) (hl : l ≤ m) (hh : m ≤ h)
    (he : f m = g m) : Correct (splice m f g) l h := by
  refine ⟨hf.first.splice hg.first hl hh he,hf.second.splice hg.second hl hh he,?_,?_⟩
  · intro s hs
    rcases le_total s m with hsm|hms
    · rw [splice_left hsm]; exact hf.residual s ⟨hs.1,hsm⟩
    rw [splice_right he hms]; exact hg.residual s ⟨hms,hs.2⟩
  intro s hs
  rcases le_total s m with hsm|hms
  · rw [splice_left hsm]; exact hf.safe s ⟨hs.1,hsm⟩
  rw [splice_right he hms]; exact hg.safe s ⟨hms,hs.2⟩

lemma check_correct {c : ℤ} {u : Seed} {r : Jet}
    (he : checkEquation c u r = true) (hs : checkRanges c (u.coefficients c r) = true) :
    let f := piece c (u.coefficients c r)
    Correct f (knot c) (knot (c+2)) ∧
      f (knot c) = atJet (u.left.scaleBy 16) ∧
      f (knot (c+2)) = atJet (r.scaleBy 16) := by
  refine ⟨⟨fun s _ => (hasDerivAt_value _ _ s).hasDerivWithinAt,
    fun s _ => (hasDerivAt_slope _ _ s).hasDerivWithinAt,
    fun _ h => equation (local_interval h) he,fun _ h => safe (local_interval h) hs⟩,?_⟩
  simp only [checkEquation,Bool.and_eq_true,decide_eq_true_eq] at he
  have h₀ : localTime c (knot c) = ((-1:ℤ):ℝ) := by
    unfold localTime knot
    push_cast
    ring
  have h₁ : localTime c (knot (c+2)) = ((1:ℤ):ℝ) := by
    unfold localTime knot
    push_cast
    ring
  exact ⟨(piece_knot _ _ _ _ h₀).trans (congrArg atJet he.1.1),
    (piece_knot _ _ _ _ h₁).trans (congrArg atJet he.1.2.1)⟩

lemma spline_correct {c : ℤ} {us : List Seed} (ht : c + 2*(us.length:ℤ) = 193)
    (h : check c us = true) :
    Correct (spline c us) (knot c) 48 ∧
      spline c us (knot c) = atJet ((joint us).scaleBy 16) ∧
      spline c us 48 = atJet ⟨0,0,0⟩ := by
  induction us generalizing c with
  | nil =>
    have hc : c = 193 := by simpa using ht
    subst c
    refine ⟨⟨?_,?_,?_,?_⟩,by norm_num [spline,joint,Jet.scaleBy],rfl⟩
    · intro s _
      simpa [spline,atJet] using
        (hasDerivWithinAt_const s (Icc (knot 193) (48:ℝ)) (0:ℝ))
    · intro s _
      simpa [spline,atJet] using
        (hasDerivWithinAt_const s (Icc (knot 193) (48:ℝ)) (0:ℝ))
    · intro s _
      norm_num [spline,atJet]
    intro s hs
    norm_num [mem_Icc,knot] at hs
    subst s
    constructor <;> norm_num [spline,atJet]
  | cons u us ih =>
    simp only [check,Bool.and_eq_true] at h
    have ht' : c+2 + 2*(us.length:ℤ) = 193 := by
      simp only [List.length_cons, Int.natCast_add,Int.natCast_one] at ht
      omega
    obtain ⟨hs,h₀,h₁⟩ := ih ht' h.2
    obtain ⟨hp,hl,hr⟩ := check_correct h.1.1 h.1.2
    have hm := hr.trans h₀.symm
    have hx : knot c ≤ knot (c+2) := by
      simp only [knot,Int.cast_add,Int.cast_ofNat]
      linarith
    have hy : knot (c+2) ≤ 48 := by
      have hc : ((c+2:ℤ):ℝ) ≤ 193 := by exact_mod_cast (show c+2 ≤ 193 by omega)
      unfold knot
      linarith
    rw [spline]
    exact ⟨hp.join hs hx hy hm,(splice_left hx).trans hl,(splice_right hm hy).trans h₁⟩

end Kpz.Profile.Painleve
