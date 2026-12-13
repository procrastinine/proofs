module

public import Mbl.Heisenberg.Rotation.Evaluation
public import Mbl.Heisenberg.Rotation.Success

/-!
# Choosing the corner used in an estimate

The maximum loss amongst the corners controls every reciprocal in a
coefficient. For each row one can attain all the maxima by a single
choice of the flags in the tree. This lets us apply the estimates
for ordered lists directly to products with several denominators.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Tree

open Finset

variable {b : Grid} {I J : Span} {X Y Z : Tree b} {l r o t u : Bool}
  {q : ℕ} {C : Certificate b q} {d : Data b} {F : Corrections b} {K : ℝ}
  {x y : Sample}

def best (L : Key b → ℝ) (X : Tree b) (J : Span) (s : Config b.volume) : Corner :=
  (univ.exists_max_image (fun c => L (X.cornerKey J s c)) univ_nonempty).choose

def peak (L : Key b → ℝ) (X : Tree b) (J : Span) (s : Config b.volume) :=
  L (X.cornerKey J s (X.best L J s))

lemma le_peak (L : Key b → ℝ) (X : Tree b) (J : Span) (s : Config b.volume) (c : Corner) :
    L (X.cornerKey J s c) ≤ X.peak L J s :=
  (univ.exists_max_image (fun c => L (X.cornerKey J s c)) univ_nonempty).choose_spec.2
    c (mem_univ c)

/-- The total loss when each inverse charges its largest reciprocal. -/
def peakLoss (L : Key b → ℝ) : Tree b → Config b.volume → ℝ
  | leaf .., _ | stop .., _ => 0
  | comm X Y o, s => peakLoss L X (Y.endpoint s (!o)) + peakLoss L Y (X.endpoint s o)
  | inv0 X J .., s => 3 * X.peak L J s + peakLoss L X s
  | inv1 X Y J _ _ t, s =>
    3 * X.peak L J s + peakLoss L X s + peakLoss L Y (X.endpoint s t)
  | inv2 X Y Z J _ _ t u, s =>
    3 * X.peak L J s + peakLoss L X s + peakLoss L Y (X.endpoint s t) + peakLoss L Z (X.endpoint s u)

/-- Information about a subtree used at its parent. -/
private structure Same (X Y : Tree b) : Prop where
  span : Y.span = X.span
  shift : Y.shift = X.shift
  weight : Y.weight = X.weight
  step : Y.step = X.step
  principal : Y.principal = X.principal
  isInv : Y.isInv = X.isInv

private lemma Same.main {X' : Tree b} (h : Same X X') (hm : X.Main J l r) :
    X'.Main J l r := by
  rcases hm with ⟨hi,hc,he,hb,ho⟩
  exact ⟨h.isInv.trans hi,by rw [h.shift]; exact hc,
    by rw [h.step,h.span]; exact he,by rw [h.span]; exact hb,by rw [h.span]; exact ho⟩

private lemma Same.aux {X' Y' : Tree b} (h : Same X X') (h' : Same Y Y') (ha : Y.Aux X J) :
    Y'.Aux X' J := by
  rcases ha with ⟨hi,hc,he,hb,ho⟩
  exact ⟨h'.isInv.trans hi,h'.shift.trans hc,by rw [h'.span,h.span]; exact he,
    by rw [h'.span]; exact hb,by rw [h'.span,h.span]; exact ho⟩

private lemma Same.endpoint {X' : Tree b} (h : Same X X') (s : Config b.volume) (t : Bool) :
    X'.endpoint s t = X.endpoint s t := by simp only [Tree.endpoint,h.shift]

private lemma marked (h : X.Valid) (L : Key b → ℝ) (s : Config b.volume) :
    ∃ Y : Tree b, Y.Valid ∧ Same X Y ∧ Y.cost L s = X.peakLoss L s := by
  induction h generalizing s with
  | leaf hk ha =>
    exact ⟨_,.leaf hk ha,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,by simp [cost,keys,peakLoss]⟩
  | @comm X Y o _ _ hin hreg hc hl ho ihx ihy =>
    obtain ⟨X',hv,hx,he⟩ := ihx (Y.endpoint s (!o))
    obtain ⟨Y',hv',hy,he'⟩ := ihy (X.endpoint s o)
    refine ⟨comm X' Y' o,.comm hv hv' (hx.isInv.trans hin) (hy.isInv.trans hreg)
      ?_ ?_ ?_,?_,?_⟩
    · simpa only [Contact,hx.shift,hx.span,hy.shift,hy.span] using hc
    · rwa [hx.principal,hy.span]
    · rwa [hy.step,hx.principal]
    · have hs : X'.span.join Y'.span = X.span.join Y.span := by rw [hx.span,hy.span]
      exact ⟨hs,congrArg₂ xor hx.shift hy.shift,congrArg₂ Nat.add hx.weight hy.weight,
        hx.principal,hs,rfl⟩
    · rw [peakLoss,← he,← he']
      simp [cost,keys,hx.endpoint,hy.endpoint,mul_add]
  | @inv0 X J _ _ _ hm hj ihx =>
    obtain ⟨X',hv,hx,he⟩ := ihx s
    let c := Span.trim b X.span J (X.best L J s)
    refine ⟨inv0 X' J c.1 c.2,.inv0 hv (hx.main (hm.trim _)) (by rwa [hx.span]),?_,?_⟩
    · constructor <;> simp [span,shift,weight,step,principal,isInv,hx.span,hx.shift,hx.weight]
    · rw [peakLoss,← he]
      simp [cost,keys,peak,cornerKey,key,hx.shift,hx.span,c,mul_add]
  | @inv1 X Y J _ _ t _ hm _ ha hj ihx ihy =>
    obtain ⟨X',hv,hx,he⟩ := ihx s
    obtain ⟨Y',hv',hy,he'⟩ := ihy (X.endpoint s t)
    let c := Span.trim b X.span J (X.best L J s)
    refine ⟨inv1 X' Y' J c.1 c.2 t,.inv1 hv (hx.main (hm.trim _)) hv'
      (hx.aux hy ha) (by rwa [hx.span,hy.span]),?_,?_⟩
    · constructor <;> simp [span,shift,weight,step,principal,isInv,hx.span,hx.shift,
        hx.weight,hy.weight]
    · rw [peakLoss,← he,← he']
      simp [cost,keys,peak,cornerKey,key,hx.shift,hx.span,c,hx.endpoint,mul_add,add_assoc]
  | @inv2 X Y Z J _ _ t u _ hm _ ha _ hb hj ihx ihy ihz =>
    obtain ⟨X',hv,hx,he⟩ := ihx s
    obtain ⟨Y',hv',hy,he'⟩ := ihy (X.endpoint s t)
    obtain ⟨Z',hv'',hz,he''⟩ := ihz (X.endpoint s u)
    let c := Span.trim b X.span J (X.best L J s)
    refine ⟨inv2 X' Y' Z' J c.1 c.2 t u,.inv2 hv (hx.main (hm.trim _)) hv'
      (hx.aux hy ha) hv'' (hx.aux hz hb) (by rwa [hx.span,hy.span,hz.span]),?_,?_⟩
    · constructor <;> simp [span,shift,weight,step,principal,isInv,hx.span,hx.shift,
        hx.weight,hy.weight,hz.weight]
    · rw [peakLoss,← he,← he',← he'']
      simp [cost,keys,peak,cornerKey,key,hx.shift,hx.span,c,hx.endpoint,mul_add,add_assoc]

def jointLoss (d : Data b) (F : Corrections b) (x y : Sample) (g : Key b) :=
  loss d F x g + loss d F y g

lemma jointLoss_nonneg (d : Data b) (F : Corrections b) (x y : Sample) (g : Key b) :
    0 ≤ jointLoss d F x y g :=
  add_nonneg (loss_nonneg _ _ _ _) (loss_nonneg _ _ _ _)

lemma cost_jointLoss (X : Tree b) (d : Data b) (F : Corrections b) (x y : Sample)
    (s : Config b.volume) :
    X.cost (jointLoss d F x y) s = X.cost (loss d F x) s + X.cost (loss d F y) s := by
  have hs (u : List (Key b)) : (u.map (jointLoss d F x y)).sum =
      (u.map (loss d F x)).sum + (u.map (loss d F y)).sum := by
    induction u with
    | nil => simp
    | cons a u ih => simp only [List.map_cons,List.sum_cons,ih,jointLoss]; ring
  rw [cost,cost,cost,hs,mul_add]

theorem Valid.peakLoss_bound (h : X.Valid) (hw : X.span.Within I)
    (hx : Success C.toFamily d F K I x) (hy : Success C.toFamily d F K I y)
    (hk : 0 ≤ K) (s : Config b.volume) :
    X.peakLoss (jointLoss d F x y) s ≤ 2 * Success.budget q K * X.weight := by
  obtain ⟨Y,hv,hs,he⟩ := marked h (jointLoss d F x y) s
  have hyw : Y.span.Within I := hs.span ▸ hw
  rw [← he,cost_jointLoss,← hs.weight]
  linarith [hx.cost hk hv hyw s,hy.cost hk hv hyw s]

end Mbl.Heisenberg.Rotation.Tree
