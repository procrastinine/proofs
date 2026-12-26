import Kpz.ThermalCorrected.RegisterList
import Kpz.ThermalCorrected.WaveExchange

/-!
# Frames for the rows of a list

The rows of a list of registers with a bounded memory give a frame at every cut of a chain. The constants depend only on
the bounds for single registers and on the lengths of the windows, and not on the list.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Yangian.Corrected.Window (Steps Local join quotient)
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace
namespace Kpz.ThermalCorrected
open StringAtlas

section Norm
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α]

/-- The extension to a longer chain does not change the norm. -/
theorem pad_norm {o m : ℕ} (h : o+m ≤ n) (X : Joint α d m) : ‖pad n o X‖ = ‖X‖ := by
  have h₁ : amplify α (Experiment.padStar h 0) X = pad n o X := rfl
  rw [← h₁]
  exact NonUnitalStarAlgHom.norm_map (amplify α (Experiment.padStar h 0)) (fun X Y hh => pad_inj h hh) X

theorem place_norm {o k l : ℕ} (h : o+(k+l) ≤ n) (X : PairM α (Cfg d k × Cfg d l)) : ‖place α h X‖ = ‖X‖ :=
  NonUnitalStarAlgHom.norm_map (place α h) (place_injective h) X

end Norm

section Mono
variable {ω : Type} [Fintype ω] [DecidableEq ω] {S J : Triple (Mat ω)} {W : StringAtlas S J} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

theorem _root_.Kpz.Yangian.Corrected.StringAtlas.Follows.mono {K δ C C' ε ε' : ℝ} {G : Rotor α K δ} {M : PairM α ω} (h : W.Follows G C ε M)
    (hC : C ≤ C') (hε : ε ≤ ε') (hδ : 0 ≤ δ) (hε' : 0 ≤ ε') : W.Follows G C' ε' M := by
  refine ⟨h.bounded,fun e => ?_⟩
  obtain ⟨φ,h₁,h₂⟩ := h.chart e
  refine ⟨φ,h₁.trans ?_,h₂.trans ?_⟩
  · have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC hδ)
    linarith
  · exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hδ)) hε ((norm_nonneg _).trans h₂ |> fun hh => by
      by_contra hn
      push Not at hn
      have := mul_neg_of_pos_of_neg (Real.exp_pos ((C+W.weight)*δ)) hn
      linarith) (Real.exp_pos _).le

end Mono

theorem sum_power {ι : Type} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (L : List ι) (h : ℕ) : (L.map fun i => f i^(h+1)).sum ≤ (L.map f).sum^(h+1) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    refine (add_le_add_right ih _).trans ?_
    have h₁ : 0 ≤ (L.map f).sum := List.sum_nonneg fun x hx => by
      obtain ⟨j,-,rfl⟩ := List.mem_map.mp hx
      exact hf j
    exact pow_add_pow_le (hf i) h₁ (Nat.succ_ne_zero h)

variable {d k l : ℕ} [NeZero d] {S₁ J₁ : Triple (Mat (Cfg d k))} {S₂ J₂ : Triple (Mat (Cfg d l))} {J₀ : Triple (Mat (Cfg d k × Cfg d l))}
  (W₁ : StringAtlas S₁ J₁) (W₂ : StringAtlas S₂ J₂) (W : StringAtlas (Spin.pairSpin S₁ S₂) J₀)

/-- Bounds for the matrices of single registers on the three windows of a cut. -/
structure SingleFrames {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {e : ℕ} {c : ℝ} (P : RegisterRows R d e c) (z : ℝ)
    (L : List ι) (h : ℕ) (C : ℝ) : Prop where
  first : ∀ i ∈ L, W₁.Follows (Rotor.single (R.size i/z) (R.size i)) C (C*R.rate z i^(h+1)) (rowMatrix (P.steps i k) 0 k : Joint (SymIdx 2 (R.size i)) d k)
  second : ∀ i ∈ L, W₂.Follows (Rotor.single (R.size i/z) (R.size i)) C (C*R.rate z i^(h+1)) (rowMatrix (P.steps i l) 0 l : Joint (SymIdx 2 (R.size i)) d l)
  whole : ∀ i ∈ L, W.Follows (Rotor.single (R.size i/z) (R.size i)) C (C*R.rate z i^(h+1))
    ((rowMatrix (P.steps i (k+l)) 0 (k+l)).submatrix (Prod.map id (cfgSplit d (rfl : k+l = k+l)).symm) (Prod.map id (cfgSplit d (rfl : k+l = k+l)).symm))
  load : ∀ i ∈ L, 2*(c/R.size i) ≤ C*R.rate z i

/-- The rows of a list give a frame at every cut. -/
theorem exists_frames (h : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {e : ℕ}
    {c : ℝ} (P : RegisterRows R d e c) {z : ℝ} {L : List ι} (hL : L.Nodup), SingleFrames W₁ W₂ W P z L h C₀ → R.weight z L ≤ 1 → 0 < R.weight z L →
      ∀ {n o : ℕ} (ho : o+(k+l) ≤ n), Nonempty (RowFrame W₁ W₂ W 64 h C (R.rotor z L hL) (Window.truncate (P.list n L) ((h+2)*e)) o ho) := by
  let q := ∑ e, ‖W₁.q e‖+∑ e, ‖W₂.q e‖+∑ e, ‖W.q e‖
  have hq₁ : 0 ≤ ∑ e, ‖W₁.q e‖ := sum_nonneg fun _ _ => norm_nonneg _
  have hq₂ : 0 ≤ ∑ e, ‖W₂.q e‖ := sum_nonneg fun _ _ => norm_nonneg _
  have hq₀ : 0 ≤ ∑ e, ‖W.q e‖ := sum_nonneg fun _ _ => norm_nonneg _
  let C := C₀+(k+l : ℕ)*(2*C₀^(h+1))*q
  have hC₁ : C₀ ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C,hC₀.trans hC₁,fun {Ω ι} _ _ _ {R e c} P {z L} hL hS hδ₁ hδ {n o} ho => ?_⟩
  let δ := R.weight z L
  let T := Window.truncate (P.list n L) ((h+2)*e)
  have hV := P.listRow n hL
  have hT : RowSystem T ((h+2)*e) := hV.system _
  have hδ₀ : 0 ≤ δ := hδ.le
  have hD : P.load L ≤ C₀*δ := by
    have k₁ : P.load L ≤ (L.map fun i => C₀*R.rate z i).sum := List.sum_le_sum fun i hi => hS.load i hi
    refine k₁.trans_eq ?_
    rw [List.sum_map_mul_left]
    rfl
  have hη : 2*(P.load L^(h+1)/((h+1).factorial : ℝ)) ≤ 2*C₀^(h+1)*(δ*δ^h) := by
    have k₁ : P.load L^(h+1)/((h+1).factorial : ℝ) ≤ P.load L^(h+1) :=
      div_le_self (pow_nonneg (P.load_nonneg L) _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
    have k₂ : P.load L^(h+1) ≤ (C₀*δ)^(h+1) := pow_le_pow_left₀ (P.load_nonneg L) hD _
    have k₃ : (C₀*δ)^(h+1) = C₀^(h+1)*(δ*δ^h) := by rw [mul_pow,pow_succ' δ]
    linarith
  have hδh : 0 ≤ δ*δ^h := by positivity
  have hsum : (L.map fun i => C₀*R.rate z i^(h+1)).sum ≤ C₀*(δ*δ^h) := by
    rw [List.sum_map_mul_left,← pow_succ']
    exact mul_le_mul_of_nonneg_left (sum_power (fun i => (R.rate_pos z i).le) L h) hC₀
  -- a window of a given length
  have hwin (o m : ℕ) (hm : m ≤ k+l) (ho : o+m ≤ n) : ∃ Z : Joint Ω d m, pad n o Z = rowMatrix T o (o+m) ∧ ‖Z‖ ≤ 1 ∧
      ‖Z-(P.list m L 0 m : Joint Ω d m)‖ ≤ (k+l : ℕ)*(2*C₀^(h+1)*(δ*δ^h)) := by
    obtain ⟨Z,hZ⟩ := exists_pad ho (hT.sites (Nat.le_add_right o m))
    refine ⟨Z,hZ,?_,?_⟩
    · rw [← pad_norm ho,hZ]
      exact norm_isometry (rowMatrix_unit (T:=T) o (o+m)).2
    · have k₁ : pad n o (P.list m L 0 m : Joint Ω d m) = (P.list n L o (o+m) : Joint Ω d n) := (P.list_shift L ho (Nat.zero_le m) le_rfl).symm
      rw [← pad_norm ho,map_sub,hZ,k₁]
      refine (hV.close (P.load_nonneg L) h (Nat.le_add_right o m) ho).trans ?_
      have k₂ : 0 ≤ 2*(P.load L^(h+1)/((h+1).factorial : ℝ)) := by have := P.load_nonneg L; positivity
      have k₃ : ((o+m-o : ℕ) : ℝ) ≤ (k+l : ℕ) := by exact_mod_cast (show o+m-o ≤ k+l by omega)
      exact mul_le_mul k₃ hη k₂ (Nat.cast_nonneg _)
  have hfit (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ q) : (L.map fun i => C₀*R.rate z i^(h+1)).sum+(k+l : ℕ)*(2*C₀^(h+1)*(δ*δ^h))*x ≤ C*(δ*δ^h) := by
    have k₁ : (k+l : ℕ)*(2*C₀^(h+1)*(δ*δ^h))*x ≤ (k+l : ℕ)*(2*C₀^(h+1)*(δ*δ^h))*q := mul_le_mul_of_nonneg_left hx' (by positivity)
    simp only [C]
    linarith
  have hC : 0 ≤ C*(δ*δ^h) := mul_nonneg (hC₀.trans hC₁) hδh
  have hε (i : ι) : 0 ≤ C₀*R.rate z i^(h+1) := mul_nonneg hC₀ (pow_nonneg (R.rate_pos z i).le _)
  obtain ⟨V,hV₁,hV₂,hV₃⟩ := hwin o k (by omega) (by omega)
  obtain ⟨X,hX₁,hX₂,hX₃⟩ := hwin (o+k) l (by omega) (by omega)
  obtain ⟨U,hU₁,hU₂,hU₃⟩ := hwin o (k+l) le_rfl ho
  let g := (cfgSplit d (rfl : k+l = k+l)).symm
  let U' : PairM Ω (Cfg d k × Cfg d l) := U.submatrix (Prod.map id g) (Prod.map id g)
  have hU' (Z : Joint Ω d (k+l)) : place Ω ho (Z.submatrix (Prod.map id g) (Prod.map id g)) = pad n o Z := by
    rw [place_apply]
    congr 1
    ext ⟨a,x⟩ ⟨b,y⟩
    simp [g]
  refine ⟨⟨hδ,hδ₁,U',V,X,?_,?_,?_,?_,hV₁,?_⟩⟩
  · have k₁ := R.product_follows z W hC₀ hε (fun i => (rowMatrix (P.steps i (k+l)) 0 (k+l)).submatrix (Prod.map id g) (Prod.map id g)) hL hS.whole
    rw [R.product_rename g,← P.list_product] at k₁
    have k₂ : ‖U'‖ ≤ 1 := by rw [← place_norm ho,hU',pad_norm ho]; exact hU₂
    have k₃ : ‖U'-(P.list (k+l) L 0 (k+l) : Joint Ω d (k+l)).submatrix (Prod.map id g) (Prod.map id g)‖ ≤ (k+l : ℕ)*(2*C₀^(h+1)*(δ*δ^h)) := by
      rw [← place_norm ho,map_sub,hU',hU',← map_sub,pad_norm ho]
      exact hU₃
    exact (k₁.near k₂ k₃ hC₀ hδ₀).mono hC₁ (hfit _ hq₀ (by simp only [q]; linarith)) hδ₀ hC
  · have k₁ := R.product_follows z W₁ hC₀ hε (fun i => rowMatrix (P.steps i k) 0 k) hL hS.first
    rw [← P.list_product] at k₁
    exact (k₁.near hV₂ hV₃ hC₀ hδ₀).mono hC₁ (hfit _ hq₁ (by simp only [q]; linarith)) hδ₀ hC
  · have k₁ := R.product_follows z W₂ hC₀ hε (fun i => rowMatrix (P.steps i l) 0 l) hL hS.second
    rw [← P.list_product] at k₁
    exact (k₁.near hX₂ hX₃ hC₀ hδ₀).mono hC₁ (hfit _ hq₂ (by simp only [q]; linarith)) hδ₀ hC
  · rw [hU',hU₁]
  · rw [hX₁,Nat.add_assoc]

end Kpz.ThermalCorrected
