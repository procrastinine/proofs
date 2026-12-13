module

public import Mbl.Heisenberg.Rotation.Runs
public import Mbl.Heisenberg.Rotation.Corrections

/-!
# Coefficients of shifted matrix elements

Each inverse uses reciprocals from up to four corners of an endpoint
rectangle. A corner on the inner edge is clipped to that edge. The
auxiliary factors multiply the diagonal entries at one of the two
endpoints of the transition.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {b : Grid} {I J : Span} {d : Data b} {F : Corrections b} {W T K Q : ℝ}

/-- Whether to move each endpoint by one step inwards. -/
abbrev Corner := Bool × Bool

def Span.trim (b : Grid) (I J : Span) (c : Corner) : Corner :=
  (c.1 && decide (J.lo < (I.base b).lo), c.2 && decide ((I.base b).hi < J.hi))

def Span.back (b : Grid) (I J : Span) (c : Corner) :=
  J.corner (trim b I J c).1 (trim b I J c).2

lemma Span.back_within (b : Grid) (I J : Span) (c : Corner) : (back b I J c).Within J :=
  corner_within _ _ _

lemma Span.back_inside (h : (I.base b).Within J) (c : Corner) :
    (I.base b).Within (back b I J c) := by
  simp only [Within,back,corner,trim,Bool.and_eq_true,decide_eq_true_eq] at *
  constructor <;> split <;> omega

inductive Mode where
  | plain
  | edge
  | mixed

def kernel : Mode → (Corner → ℝ) → ℝ
  | .plain, f => f (false,false)
  | .edge, f => -(f (false,false)*f (true,true))
  | .mixed, f => f (false,false)*f (true,true)*(f (true,false)+f (false,true))

namespace Tree

variable {X : Tree b} {l r : Bool}

/-- Changing the marked corner does not change the test rectangle. -/
lemma Main.trim (h : X.Main J l r) (c : Corner) :
    X.Main J (Span.trim b X.span J c).1 (Span.trim b X.span J c).2 :=
  { h with inside := Span.back_inside (h.inside.trans (Span.corner_within _ _ _)) c }

def cornerKey (X : Tree b) (J : Span) (s : Config b.volume) (c : Corner) :=
  X.key J (Span.trim b X.span J c).1 (Span.trim b X.span J c).2 s

lemma Main.corner_key (h : X.Main J l r) (hx : X.Valid) (s : Config b.volume) (c : Corner) :
    (X.cornerKey J s c).Valid := (h.trim c).key_valid hx s

def reciprocal (d : Data b) (F : Corrections b) (X : Tree b) (J : Span)
    (ω : Sample) (s : Config b.volume) (c : Corner) : ℝ :=
  ((X.cornerKey J s c).value d F ω)⁻¹

def mult (d : Data b) (F : Corrections b) (X : Tree b) (J : Span) (m : Mode)
    (ω : Sample) (s : Config b.volume) : ℝ := kernel m (reciprocal d F X J ω s)

/-- Source minus target. -/
def signed (t : Bool) (z : ℂ) : ℂ := if t then -(z.re:ℂ) else (z.re:ℂ)

/-- The sign of a term in the commutator. -/
def sign (o : Bool) : ℝ := if o then 1 else -1

def scalar (d : Data b) (F : Corrections b) :
    Tree b → Sample → Config b.volume → ℂ
  | leaf k δ, ω, s => d.P k ω s (xor s δ)
  | comm X Y o, ω, s => ((sign o * X.factor Y : ℝ):ℂ) *
      scalar d F X ω (Y.endpoint s (!o)) * scalar d F Y ω (X.endpoint s o)
  | inv0 X J .., ω, s => (mult d F X J .plain ω s : ℂ) * scalar d F X ω s
  | inv1 X Y J _ _ t, ω, s => (mult d F X J .edge ω s : ℂ) * scalar d F X ω s *
      signed t (scalar d F Y ω (X.endpoint s t))
  | inv2 X Y Z J _ _ t u, ω, s => (mult d F X J .mixed ω s : ℂ) * scalar d F X ω s *
      signed t (scalar d F Y ω (X.endpoint s t)) * signed u (scalar d F Z ω (X.endpoint s u))
  | stop .., _, _ => 0

lemma endpoint_congr {S : Finset ℤ} {s v : Config b.volume}
    (he : ∀ i : ↥b.volume, i.val ∈ S → s i = v i) (X : Tree b) (t : Bool)
    (i : ↥b.volume) (hi : i.val ∈ S) : X.endpoint s t i = X.endpoint v t i := by
  cases t <;> simp [endpoint,xor,he i hi]

lemma cornerKey_reads (X : Tree b) (J : Span) (c : Corner) :
    Reads (J.sites b) (fun s => X.cornerKey J s c) := by
  intro s v he
  let S := (Span.back b X.span J c).sites b
  have hs : S ⊆ J.sites b := (Span.back_within _ _ _ _).sites_subset b
  have h₁ : mask S s = mask S v := by
    funext i
    by_cases h : i.val ∈ S
    · simp [mask,h,he i (hs h)]
    simp [mask,h]
  have h₂ : mask S (xor s X.shift) = mask S (xor v X.shift) := by
    funext i
    by_cases h : i.val ∈ S
    · simp [mask,xor,h,he i (hs h)]
    simp [mask,h]
  exact Key.ext rfl rfl h₁ h₂

lemma mult_reads (X : Tree b) (J : Span) (m : Mode) (ω : Sample) :
    Reads (J.sites b) (mult d F X J m ω) := by
  intro s v he
  unfold mult
  congr 1
  funext c
  unfold reciprocal
  rw [show X.cornerKey J s c = X.cornerKey J v c from cornerKey_reads X J c s v he]

lemma Valid.reads (h : X.Valid) (hd : Prepared d W T K Q) (F : Corrections b) (ω : Sample) :
    Reads (X.span.sites b) (scalar d F X ω) := by
  induction h with
  | @leaf k δ hk _ =>
    change Reads ((Span.initial b k).sites b) (fun s => d.P k ω s (xor s δ))
    rw [Span.initial_sites]
    exact reads_entry (hd.P_support k hk ω) δ
  | @comm X Y o _ _ _ _ _ _ _ hx hy =>
    intro s v he
    rw [scalar,scalar,hx.mono ((Span.within_join_left X.span Y.span).sites_subset b)
      _ _ (endpoint_congr he Y (!o)),hy.mono ((Span.within_join_right X.span Y.span).sites_subset b)
      _ _ (endpoint_congr he X o)]
  | @inv0 X J _ _ hx hm _ ih =>
    intro s v he
    rw [scalar,scalar,mult_reads X J .plain ω s v he,
      ih.mono ((hm.within hx.span).sites_subset b) s v he]
  | @inv1 X Y J _ _ t hx hm _ ha _ ihx ihy =>
    intro s v he
    rw [scalar,scalar,mult_reads X J .edge ω s v he,
      ihx.mono ((hm.within hx.span).sites_subset b) s v he,
      ihy.mono (ha.inside.sites_subset b) _ _ (endpoint_congr he X t)]
  | @inv2 X Y Z J _ _ t u hx hm _ ha _ hz _ ihx ihy ihz =>
    intro s v he
    rw [scalar,scalar,mult_reads X J .mixed ω s v he,
      ihx.mono ((hm.within hx.span).sites_subset b) s v he,
      ihy.mono (ha.inside.sites_subset b) _ _ (endpoint_congr he X t),
      ihz.mono (hz.inside.sites_subset b) _ _ (endpoint_congr he X u)]

lemma signed_measurable {S : Finset ℤ} {f : Sample → ℂ}
    (t : Bool) (hf : Measurable[localSpace field S] f) :
    Measurable[localSpace field S] (fun ω => signed t (f ω)) := by
  have h := Complex.measurable_ofReal.comp (Complex.measurable_re.comp hf)
  cases t
  · exact h
  exact h.neg

lemma Main.mult_measurable (h : X.Main J l r) (hx : X.Valid)
    (hd : Prepared d W T K Q) (hf : F.Local) (m : Mode) (s : Config b.volume) :
    Measurable[localSpace field (J.sites b)] (fun ω => (mult d F X J m ω s : ℂ)) := by
  have hrec (c : Corner) :
      Measurable[localSpace field (J.sites b)] (fun ω => reciprocal d F X J ω s c) := by
    have hw : (X.cornerKey J s c).span.Within J := Span.corner_within _ _ _
    exact (((h.corner_key hx s c).value_local hd hf).mono
      (localSpace_mono (hw.sites_subset b)) le_rfl).inv
  apply Complex.measurable_ofReal.comp
  cases m
  · exact hrec _
  · exact ((hrec _).mul (hrec _)).neg
  exact ((hrec _).mul (hrec _)).mul ((hrec _).add (hrec _))

lemma Valid.measurable (h : X.Valid) (hd : Prepared d W T K Q)
    (hf : F.Local) (s : Config b.volume) :
    Measurable[localSpace field (X.span.sites b)] (fun ω => scalar d F X ω s) := by
  induction h generalizing s with
  | @leaf k δ hk _ =>
    rw [Tree.span,Span.initial_sites]
    exact (Matrix.measurable_apply (i := s) (j := xor s δ)).comp (hd.P_local k hk)
  | @comm X Y o _ _ _ _ _ _ _ hx hy =>
    exact (measurable_const.mul ((hx (Y.endpoint s (!o))).mono
      (localSpace_mono ((Span.within_join_left X.span Y.span).sites_subset b)) le_rfl)).mul
      ((hy (X.endpoint s o)).mono
        (localSpace_mono ((Span.within_join_right X.span Y.span).sites_subset b)) le_rfl)
  | inv0 hx hm _ ih =>
    exact (hm.mult_measurable hx hd hf .plain s).mul
      ((ih s).mono (localSpace_mono ((hm.within hx.span).sites_subset b)) le_rfl)
  | @inv1 X Y J _ _ t hx hm _ ha _ ihx ihy =>
    exact ((hm.mult_measurable hx hd hf .edge s).mul
      ((ihx s).mono (localSpace_mono ((hm.within hx.span).sites_subset b)) le_rfl)).mul
        (signed_measurable t ((ihy (X.endpoint s t)).mono
          (localSpace_mono (ha.inside.sites_subset b)) le_rfl))
  | @inv2 X Y Z J _ _ t u hx hm _ ha _ hz _ ihx ihy ihz =>
    exact (((hm.mult_measurable hx hd hf .mixed s).mul
      ((ihx s).mono (localSpace_mono ((hm.within hx.span).sites_subset b)) le_rfl)).mul
        (signed_measurable t ((ihy (X.endpoint s t)).mono
          (localSpace_mono (ha.inside.sites_subset b)) le_rfl))).mul
        (signed_measurable u ((ihz (X.endpoint s u)).mono
          (localSpace_mono (hz.inside.sites_subset b)) le_rfl))

variable {G : Corrections b} {n : ℕ}

lemma mult_congr (d : Data b) (X : Tree b) (J : Span) (m : Mode)
    (hg : ∀ L, L.Valid b → L.len < n → F L = G L) (hl : X.span.len ≤ n) :
    mult d F X J m = mult d G X J m := by
  funext ω s
  unfold mult
  congr 1
  funext c
  unfold reciprocal Key.value
  congr 2
  refine Finset.sum_congr rfl fun L hL => ?_
  obtain ⟨hv,he,_⟩ := Span.mem_shorter.mp hL
  change L.len < X.span.len at he
  rw [Key.delta,Key.delta,hg L hv (he.trans_le hl)]

/-- Reciprocals read only shorter diagonal corrections. -/
lemma Valid.congr (h : X.Valid) (d : Data b)
    (hg : ∀ L, L.Valid b → L.len < n → F L = G L)
    (hi : X.isInv = true → X.principal.len ≤ n) (hs : X.step.len ≤ n) :
    scalar d F X = scalar d G X := by
  induction h with
  | leaf => rfl
  | @comm X Y _ _ _ hInv hReg _ _ ho ihx ihy =>
    have hh : X.principal.len ≤ n := hs
    have hstep : X.step.len ≤ n := by
      cases X <;> simp [isInv,step,Span.len] at hInv ⊢
    funext ω s
    rw [scalar,scalar,ihx (fun _ => hh) hstep,ihy (by simp [hReg]) (ho.le.trans hh)]
  | @inv0 X J _ _ _ hm _ ih =>
    have hl : X.span.len ≤ n := hi rfl
    funext ω s
    rw [scalar,scalar,mult_congr d X J _ hg hl,
      ih (by simp [hm.regular]) (hm.earlier.le.trans hl)]
  | @inv1 X Y J _ _ _ _ hm hy ha _ ihx ihy =>
    have hl : X.span.len ≤ n := hi rfl
    funext ω s
    rw [scalar,scalar,mult_congr d X J _ hg hl,
      ihx (by simp [hm.regular]) (hm.earlier.le.trans hl),
      ihy (by simp [ha.regular]) (hy.step_le.trans (ha.shorter.le.trans hl))]
  | @inv2 X Y Z J _ _ _ _ _ hm hy ha hz hu _ ihx ihy ihz =>
    have hl : X.span.len ≤ n := hi rfl
    funext ω s
    rw [scalar,scalar,mult_congr d X J _ hg hl,
      ihx (by simp [hm.regular]) (hm.earlier.le.trans hl),
      ihy (by simp [ha.regular]) (hy.step_le.trans (ha.shorter.le.trans hl)),
      ihz (by simp [hu.regular]) (hz.step_le.trans (hu.shorter.le.trans hl))]

end Tree

end Mbl.Heisenberg.Rotation

