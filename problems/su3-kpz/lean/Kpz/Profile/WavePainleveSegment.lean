module

public import Kpz.Profile.WavePainleveParts

/-!
# Real solutions on one panel

Both endpoint tests include the values of the six coordinates and
their derivatives. No differentiability across a knot is assumed.
-/

@[expose] public section

noncomputable section

open Set Polynomial

namespace Kpz.Profile.Painleve

def readRow (p : Row ℤ) : Row ℝ :=
  ⟨p.x.map (fun n : ℤ => (n:ℝ)/unitScale),p.d.map (fun n : ℤ => 4*(n:ℝ)/unitScale)⟩

private lemma at_integer (p : ℤ[X]) (t : ℤ) :
    aeval (t:ℝ) p = ((p.eval t : ℤ) : ℝ) := by
  rw [aeval_def]
  exact eval₂_at_apply (Int.castRingHom ℝ) t

lemma sample_boundary {c : ℤ} {s : ℝ} {t : ℤ} (p : Six (List ℤ)) (h : localTime c s = t) :
    sample c p s = readRow (tip p t) := by
  simp only [sample,readRow,tip,Six.map,value,slope,h,jet_eval,at_integer]

lemma Solution.join {b y l m r : ℝ} {p z : ℝ → Row ℝ} {f : ℝ → State}
    (hp : Solution b y f p l m) (hz : Solution b y f z m r)
    (hl : l ≤ m) (hr : m ≤ r) (he : p m = z m) :
    Solution b y f (splice m p z) l r := by
  refine ⟨hp.h.splice hz.h hl hr he,hp.f'.splice hz.f' hl hr he,
    hp.t.splice hz.t hl hr he,hp.u.splice hz.u hl hr he,
    hp.v.splice hz.v hl hr he,hp.j.splice hz.j hl hr he,?_⟩
  intro s hs
  rcases le_total s m with h|h
  · rw [splice_left h]
    exact hp.valid s ⟨hs.1,h⟩
  rw [splice_right he h]
  exact hz.valid s ⟨h,hs.2⟩

lemma Solution.replace {b y l r : ℝ} {p : ℝ → Row ℝ} {f g : ℝ → State}
    (hp : Solution b y f p l r) (he : ∀ s ∈ Icc l r, f s = g s) :
    Solution b y g p l r := by
  refine ⟨hp.h,hp.f',hp.t,hp.u,hp.v,hp.j,?_⟩
  intro s hs
  rw [← he s hs]
  exact hp.valid s hs

lemma single_panel {b Y c : ℤ} {q : List ℤ} {e : Entry} {l r : Row ℤ}
    (hc : inspect b Y q e l r = true) :
    ∃ p, Solution b (Y/(unitScale:ℝ)) (piece c q) p (knot c) (knot (c+2)) ∧
      p (knot c) = readRow l ∧ p (knot (c+2)) = readRow r := by
  simp only [inspect,Bool.and_eq_true,decide_eq_true_eq] at hc
  let t := fit b Y q e l r
  have h₀ : localTime c (knot c) = ((-1:ℤ):ℝ) := by
    unfold localTime knot
    push_cast
    ring
  have h₁ : localTime c (knot (c+2)) = ((1:ℤ):ℝ) := by
    unfold localTime knot
    push_cast
    ring
  refine ⟨sample c t,⟨?_,?_,?_,?_,?_,?_,?_⟩,
    (sample_boundary t h₀).trans (congrArg readRow hc.1.1),
    (sample_boundary t h₁).trans (congrArg readRow hc.1.2)⟩
  · exact fun s _ => (hasDerivAt_value c t.h s).hasDerivWithinAt
  · exact fun s _ => (hasDerivAt_value c t.f s).hasDerivWithinAt
  · exact fun s _ => (hasDerivAt_value c t.t s).hasDerivWithinAt
  · exact fun s _ => (hasDerivAt_value c t.u s).hasDerivWithinAt
  · exact fun s _ => (hasDerivAt_value c t.v s).hasDerivWithinAt
  · exact fun s _ => (hasDerivAt_value c t.j s).hasDerivWithinAt
  exact fun s hs => pointwise_valid (local_interval hs) hc.2

end Kpz.Profile.Painleve
