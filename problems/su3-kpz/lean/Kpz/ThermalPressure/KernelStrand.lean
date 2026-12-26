import Kpz.ThermalPressure.KernelThread

/-!
# Overlaps of groups of rows

A strand is a group of rows at one cut whose data are holomorphic in two
rapidities, and which at real rapidities acts on the chain by a bounded
operator. Two strands whose registers can be exchanged give a holomorphic
overlap of transported local vectors. Its size is bounded by the norms of
the gates, of the exchange and of the end terms near the cut only.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.ThermalHierarchy Kpz.ThermalCurrent.Laurent Kpz.Yangian.Mixed
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

section Embeddings
variable {K A B : Type} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B]

lemma embA_star (e : K ≃ A × B) (X : Mat A) : (embA e X)ᴴ = embA e Xᴴ := by
  ext i j
  simp only [conjTranspose_apply,embA_apply,star_mul',apply_ite star,star_one,star_zero]
  simp only [eq_comm]

lemma embA_norm (e : K ≃ A × B) (X : Mat A) : ‖embA e X‖ ≤ ‖X‖ :=
  NonUnitalStarAlgHom.norm_apply_le
    ({ embA e with map_star' := fun X => (embA_star e X).symm } : Mat A →⋆ₐ[ℂ] Mat K) X

lemma embA_reversed {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (e : K ≃ A × B) (f : K ≃ C × D) {X X' : Mat A} {Y Y' : Mat C} (h : X' = Xᴴ) (h' : Y' = Yᴴ) :
    embA e X' * embA f Y' = (embA f Y * embA e X)ᴴ := by
  rw [conjTranspose_mul,embA_star,embA_star,h,h']

end Embeddings

variable {k : ℕ} [NeZero k] {η : Bond k}

/-- A group of rows with holomorphic data. -/
structure Strand (g : GibbsLimit η 1) where
  Aux : Type
  [finite : Fintype Aux]
  [equal : DecidableEq Aux]
  [nonempty : Nonempty Aux]
  field : CutField k Aux
  gate : ℝ → ℝ → Gate Aux k
  input : ℝ → ℝ → Term Aux k
  real : ∀ u v, field.At η u v (gate u v) (input u v)
  op : ℝ → ℝ → g.form.H →L[ℂ] g.form.H
  moves : ∀ u v, Moves g (gate u v) (op u v)

attribute [instance] Strand.finite Strand.equal Strand.nonempty

namespace Strand
variable {g : GibbsLimit η 1}

/-- The partition ratio of the group. -/
def mass (A : Strand g) (u v : ℝ) : ℂ := limit η 1 (A.input u v)

/-- The rows of `B` after those of `A`. -/
def join (A B : Strand g) : Strand g where
  Aux := A.Aux × B.Aux
  field := A.field.join B.field
  gate u v := joinGate (A.gate u v) (B.gate u v)
  input u v := incoming (A.input u v) (B.gate u v).R (B.input u v)
  real u v := (A.real u v).join (B.real u v)
  op u v := B.op u v ∘L A.op u v
  moves u v := (A.moves u v).join (B.real u v).train (B.moves u v)

lemma join_mass (A B : Strand g) (u v : ℝ) : (A.join B).mass u v = A.mass u v * B.mass u v :=
  (B.real u v).mass _

/-- Bounds on the gates and on the end term. -/
structure Sized (A : Strand g) (ρ b : ℝ) : Prop where
  large : 1 ≤ ρ
  gate : ∀ w ∈ strip, ∀ z ∈ strip, ‖A.field.R w z‖ ≤ ρ
  inverse : ∀ w ∈ strip, ∀ z ∈ strip, ‖A.field.S w z‖ ≤ ρ
  out : ∀ w ∈ strip, ∀ z ∈ strip, ‖A.field.Y w z‖ ≤ b

lemma Sized.join {A B : Strand g} {ρ σ a b : ℝ} (h : A.Sized ρ a) (h' : B.Sized σ b) :
    (A.join B).Sized (ρ*σ) (a+ρ*b*ρ) where
  large := one_le_mul_of_one_le_of_one_le h.large h'.large
  gate w hw z hz := (norm_mul_le _ _).trans (mul_le_mul ((embA_norm _ _).trans (h.gate w hw z hz))
    ((embA_norm _ _).trans (h'.gate w hw z hz)) (norm_nonneg _) (zero_le_one.trans h.large))
  inverse w hw z hz := by
    rw [mul_comm]
    exact (norm_mul_le _ _).trans (mul_le_mul ((embA_norm _ _).trans (h'.inverse w hw z hz))
      ((embA_norm _ _).trans (h.inverse w hw z hz)) (norm_nonneg _) (zero_le_one.trans h'.large))
  out w hw z hz := by
    have hr := zero_le_one.trans h.large
    refine (norm_add_le _ _).trans (add_le_add ((embA_norm _ _).trans (h.out w hw z hz)) ?_)
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
      ((embA_norm _ _).trans (h.gate w hw z hz)) ((embA_norm _ _).trans (h'.out w hw z hz))
      (norm_nonneg _) hr)) ((embA_norm _ _).trans (h.inverse w hw z hz)) (norm_nonneg _) ?_)
    exact mul_nonneg hr ((norm_nonneg _).trans (h'.out w hw z hz))

/-- An exchange of the registers of two groups, bounded by `κ`. -/
structure Crossing (A B : Strand g) (κ : ℝ) where
  E : ℂ → ℂ → PairM A.Aux B.Aux
  D : ℂ → ℂ → PairM A.Aux B.Aux
  exchange : StripField E
  inverse : StripField D
  star : ∀ u v : ℝ, D u v = (E u v)ᴴ
  unit : ∀ u v : ℝ, (E u v)ᴴ * E u v = 1
  swaps : ∀ u v : ℝ, Swaps (E u v) (A.gate u v).R (B.gate u v).R
  large : 1 ≤ κ
  bound : ∀ w ∈ strip, ∀ z ∈ strip, ‖E w z‖ ≤ κ ∧ ‖D w z‖ ≤ κ

private lemma product_unit {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : Mat ι}
    (h : Xᴴ * X = 1) (h' : Yᴴ * Y = 1) : (X*Y)ᴴ * (X*Y) = 1 := by
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Xᴴ,h,Matrix.one_mul,h']

private lemma embA_unit {K A B : Type} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (e : K ≃ A × B) {X : Mat A} (h : Xᴴ * X = 1) :
    (embA e X)ᴴ * embA e X = 1 := by rw [embA_star,← map_mul,h,map_one]

/-- A group passes two others one at a time. -/
def Crossing.append {A B C : Strand g} {κ τ : ℝ} (X : Crossing A B κ) (Y : Crossing A C τ) :
    Crossing A (B.join C) (κ*τ) where
  E w z := inner B.Aux (Y.E w z) * outer C.Aux (X.E w z)
  D w z := outer C.Aux (X.D w z) * inner B.Aux (Y.D w z)
  exchange := (Y.exchange.hom _).mul (X.exchange.hom _)
  inverse := (X.inverse.hom _).mul (Y.inverse.hom _)
  star u v := embA_reversed _ _ (X.star u v) (Y.star u v)
  unit u v := product_unit (embA_unit _ (Y.unit u v)) (embA_unit _ (X.unit u v))
  swaps u v := by
    have h := swaps_append (X.swaps u v) (Y.swaps u v)
    rwa [← join_gate] at h
  large := one_le_mul_of_one_le_of_one_le X.large Y.large
  bound w hw z hz := by
    obtain ⟨h₁,h₂⟩ := X.bound w hw z hz
    obtain ⟨h₃,h₄⟩ := Y.bound w hw z hz
    have hk := zero_le_one.trans X.large
    have ht := zero_le_one.trans Y.large
    constructor
    · rw [mul_comm κ]
      exact (norm_mul_le _ _).trans (mul_le_mul ((embA_norm _ _).trans h₃)
        ((embA_norm _ _).trans h₁) (norm_nonneg _) ht)
    · exact (norm_mul_le _ _).trans (mul_le_mul ((embA_norm _ _).trans h₂)
        ((embA_norm _ _).trans h₄) (norm_nonneg _) hk)

/-- Two groups pass a third one together. -/
def Crossing.prepend {A B C : Strand g} {κ τ : ℝ} (X : Crossing A C κ) (Y : Crossing B C τ) :
    Crossing (A.join B) C (κ*τ) where
  E w z := around B.Aux (X.E w z) * lower A.Aux (Y.E w z)
  D w z := lower A.Aux (Y.D w z) * around B.Aux (X.D w z)
  exchange := (X.exchange.hom _).mul (Y.exchange.hom _)
  inverse := (Y.inverse.hom _).mul (X.inverse.hom _)
  star u v := embA_reversed _ _ (Y.star u v) (X.star u v)
  unit u v := product_unit (embA_unit _ (X.unit u v)) (embA_unit _ (Y.unit u v))
  swaps u v := by
    have h := swaps_prepend (X.swaps u v) (Y.swaps u v)
    rwa [← join_gate] at h
  large := one_le_mul_of_one_le_of_one_le X.large Y.large
  bound w hw z hz := by
    obtain ⟨h₁,h₂⟩ := X.bound w hw z hz
    obtain ⟨h₃,h₄⟩ := Y.bound w hw z hz
    have hk := zero_le_one.trans X.large
    have ht := zero_le_one.trans Y.large
    constructor
    · exact (norm_mul_le _ _).trans (mul_le_mul ((embA_norm _ _).trans h₁)
        ((embA_norm _ _).trans h₃) (norm_nonneg _) hk)
    · rw [mul_comm κ]
      exact (norm_mul_le _ _).trans (mul_le_mul ((embA_norm _ _).trans h₄)
        ((embA_norm _ _).trans h₂) (norm_nonneg _) ht)

variable {A B : Strand g} {κ ρ b : ℝ} {r : ℕ}

private lemma crossed_norm {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {n : ℕ} {ρ M : ℝ}
    (hρ : 1 ≤ ρ) {F F' B B' : Term α k} (h : ‖F‖ ≤ ρ) (h' : ‖F'‖ ≤ ρ) (hb : ‖B‖ ≤ ρ)
    (hb' : ‖B'‖ ≤ ρ) {X : Joint α k (edges n+1)} (hx : ‖X‖ ≤ M) :
    ‖crossed r F F' B B' X‖ ≤ (ρ^(r+1))^4 * M := by
  have hp : 0 ≤ ρ^(r+1) := by positivity
  have hm := (norm_nonneg X).trans hx
  have h₁ := run_norm (r:=r+1) hρ h (headRun r n) headRun_length
  have h₂ := run_norm (r:=r+1) hρ hb (headRun r n).reverse
    (by rw [List.length_reverse]; exact headRun_length)
  have h₃ := run_norm (r:=r+1) hρ hb' (tailRun r n).reverse
    (by rw [List.length_reverse]; exact tailRun_length)
  have h₄ := run_norm (r:=r+1) hρ h' (tailRun r n) tailRun_length
  have hc : ‖run (tailRun r n).reverse B' * X * run (tailRun r n) F'‖ ≤
      ρ^(r+1) * M * ρ^(r+1) := (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul h₃ hx (norm_nonneg _) hp)) h₄ (norm_nonneg _) (by positivity))
  unfold crossed
  refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul h₁ hc (norm_nonneg _) hp)) h₂ (norm_nonneg _) (by positivity)).trans_eq (by ring))

/-- The bound on the overlap of two groups. -/
def overlapCost (η : Bond k) (κ ρ b : ℝ) (r : ℕ) (M : ℝ) : ℝ :=
  2 * centrePrice η (-1) (b + ρ*‖η.h‖*ρ + ‖η.h‖) 2 * (κ^2 * (ρ^(r+1))^8 * M)

/-- The observable at the cut whose expectation is the overlap of two transported vectors. -/
def seen (X : Crossing A B κ) (r : ℕ) (x y : Loc k) (n : ℕ) (w z : ℂ) :
    Joint (A.Aux × B.Aux) k (edges n+1) :=
  auxHom (A.Aux × B.Aux) _ (X.D w z) *
    crossed r (gB A.Aux (B.field.R w z)) (gA B.Aux (A.field.R w z)) (gB A.Aux (B.field.S w z))
      (gA B.Aux (A.field.S w z)) (siteHom (A.Aux × B.Aux) _ (box η 1 x n)ᴴ) *
    auxHom (A.Aux × B.Aux) _ (X.E w z) *
    crossed r (gA B.Aux (A.field.R w z)) (gB A.Aux (B.field.R w z)) (gA B.Aux (A.field.S w z))
      (gB A.Aux (B.field.S w z)) (siteHom (A.Aux × B.Aux) _ (box η 1 y n))

lemma seen_observables (X : Crossing A B κ) (r : ℕ) (x y : Loc k) :
    Observables (seen X r x y) := by
  have hF := A.field.gate.hom (gA B.Aux)
  have hF' := A.field.inverse.hom (gA B.Aux)
  have hH := B.field.gate.hom (gB A.Aux)
  have hH' := B.field.inverse.hom (gB A.Aux)
  have hxb : ∃ M, ∀ n, ‖siteHom (A.Aux × B.Aux) (Cfg k (edges n+1)) (box η 1 x n)ᴴ‖ ≤ M := by
    obtain ⟨M,hM⟩ := box_bound η 1 (A.Aux × B.Aux) x
    exact ⟨M,fun n => by
      rw [← conjTranspose_siteHom,Matrix.l2_opNorm_conjTranspose]; exact hM n⟩
  exact (((Observables.register X.inverse).mul
    (Observables.crossed (r:=r) hH hF hH' hF' hxb)).mul (Observables.register X.exchange)).mul
    (Observables.crossed (r:=r) hF hH hF' hH' (box_bound η 1 (A.Aux × B.Aux) y))

lemma seen_limit (X : Crossing A B κ) {x y : Loc k} (hx : Supported x r) (hy : Supported y r)
    (u v : ℝ) : Tendsto (fun n => raw η 1 ((A.field.join B.field).energy η n u v)
      (seen X r x y n u v)) atTop (𝓝 (⟪A.op u v (g.form.embed x),B.op u v (g.form.embed y)⟫_ℂ *
        (A.mass u v * B.mass u v))) := by
  have ht := (A.real u v).join (B.real u v)
  have hp := (carried_overlap ht.train (B.real u v).train (X.swaps u v)
    (X.unit u v) (A.moves u v x) (B.moves u v y)).mul ht.ratio
  rw [(B.real u v).mass] at hp
  refine hp.congr' ?_
  filter_upwards [eventually_ge_atTop r] with n hn
  rw [← ht.energy,← raw_gibbs _ _ (ht.train.centre_herm n),
    left_star,near_second _ _ (box_central η 1 hx n).adjoint hn,rightSeen,
    near_first _ _ (box_central η 1 hy n) hn,seen,X.star,(A.real u v).inverse,
    (B.real u v).inverse,(A.real u v).gate,(B.real u v).gate]

lemma seen_norm (X : Crossing A B κ) {σ a : ℝ} (hA : A.Sized ρ a) (hB : B.Sized σ b)
    (x y : Loc k) (n : ℕ) {w z : ℂ} (hw : w ∈ strip) (hz : z ∈ strip) :
    ‖seen X r x y n w z‖ ≤ κ^2 * ((ρ*σ)^(r+1))^8 *
      (‖siteHom (A.Aux × B.Aux) (Cfg k (edges n+1)) (box η 1 x n)‖ *
        ‖siteHom (A.Aux × B.Aux) (Cfg k (edges n+1)) (box η 1 y n)‖) := by
  have hρ := hA.large
  have hσ := hB.large
  have hκ : 0 ≤ κ := zero_le_one.trans X.large
  have h₁ : 1 ≤ ρ*σ := one_le_mul_of_one_le_of_one_le hρ hσ
  have hl : ρ ≤ ρ*σ := le_mul_of_one_le_right (by linarith) hσ
  have hr : σ ≤ ρ*σ := le_mul_of_one_le_left (by linarith) hρ
  have f₁ := (embA_norm (eqA1 A.Aux B.Aux k) _).trans ((hA.gate w hw z hz).trans hl)
  have f₂ := (embA_norm (eqA1 A.Aux B.Aux k) _).trans ((hA.inverse w hw z hz).trans hl)
  have f₃ := (embA_norm (eqB1 A.Aux B.Aux k) _).trans ((hB.gate w hw z hz).trans hr)
  have f₄ := (embA_norm (eqB1 A.Aux B.Aux k) _).trans ((hB.inverse w hw z hz).trans hr)
  have hx : ‖siteHom (A.Aux × B.Aux) (Cfg k (edges n+1)) (box η 1 x n)ᴴ‖ ≤
      ‖siteHom (A.Aux × B.Aux) (Cfg k (edges n+1)) (box η 1 x n)‖ := by
    rw [← conjTranspose_siteHom,Matrix.l2_opNorm_conjTranspose]
  have c₁ := crossed_norm (r:=r) h₁ f₃ f₁ f₄ f₂ hx
  have c₂ := crossed_norm (r:=r) h₁ f₁ f₃ f₂ f₄
    (le_refl ‖siteHom (A.Aux × B.Aux) (Cfg k (edges n+1)) (box η 1 y n)‖)
  obtain ⟨b₁,b₂⟩ := X.bound w hw z hz
  have hD := (aux_norm (d:=k) (n:=edges n+1) (X.D w z)).trans b₂
  have hE := (aux_norm (d:=k) (n:=edges n+1) (X.E w z)).trans b₁
  have hp : 0 ≤ ((ρ*σ)^(r+1))^4 := by positivity
  unfold seen
  refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul hD c₁ (norm_nonneg _) hκ)) hE (norm_nonneg _)
      (by positivity))) c₂ (norm_nonneg _) (by positivity)).trans_eq (by ring))

/-- The overlap of two transported local vectors, continued to complex rapidities. -/
theorem overlap (X : Crossing A B κ) {σ a : ℝ} (hA : A.Sized ρ a) (hB : B.Sized σ b) {x y : Loc k}
    (hx : Supported x r) (hy : Supported y r) {M : ℝ}
    (hm : ∀ n, r ≤ n → ‖siteHom (A.Aux × B.Aux) (Cfg k (edges n+1)) (box η 1 x n)‖ *
      ‖siteHom (A.Aux × B.Aux) (Cfg k (edges n+1)) (box η 1 y n)‖ ≤ M) :
    ∃ K : StripKernel (fun u v => ⟪A.op u v (g.form.embed x),B.op u v (g.form.embed y)⟫_ℂ *
        (A.mass u v * B.mass u v)),
      (∀ w ∈ strip, ∀ z ∈ strip, Tendsto (fun n => raw η 1 ((A.field.join B.field).energy η n w z)
        (seen X r x y n w z)) atTop (𝓝 (K.K w z))) ∧
      ∀ w ∈ strip, ∀ z ∈ strip, ‖K.K w z‖ ≤ overlapCost η κ (ρ*σ) (a+ρ*b*ρ) r M := by
  obtain ⟨K,hK⟩ := (A.field.join B.field).kernel η 1 (seen_observables X r x y)
    (seen_limit X hx hy)
  have hs := hA.join hB
  have h₀ : 0 ≤ ρ*σ := zero_le_one.trans hs.large
  refine ⟨K,hK,fun w hw z hz => le_of_tendsto (hK w hw z hz).norm ?_⟩
  filter_upwards [eventually_ge_atTop r] with n hn
  have hsize : size η ((A.field.join B.field).R w z) ((A.field.join B.field).S w z)
      ((A.field.join B.field).Y w z) ≤ (a+ρ*b*ρ) + (ρ*σ)*‖η.h‖*(ρ*σ) + ‖η.h‖ := by
    refine add_le_add (add_le_add (hs.out w hw z hz) ?_) le_rfl
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hs.gate w hw z hz) (norm_nonneg _))
      (hs.inverse w hw z hz) (norm_nonneg _) (by positivity)
  refine (raw_bound η 1 _ _ _ _ hsize).trans ?_
  rw [overlapCost]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold centrePrice; positivity)
  exact (seen_norm X hA hB x y n hw hz).trans (mul_le_mul_of_nonneg_left (hm n hn) (by positivity))

end Strand
end Kpz.ThermalPressure.Kernel
