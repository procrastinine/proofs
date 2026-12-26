import Kpz.YangianCorrected.RescaledFamily
import Kpz.YangianCorrected.WindowExchange

/-!
# The row of a register with a rescaled first correction

The row of a chain is a product over the sites, and each factor uses only a bounded window. Rescaling a correction at the first site changes the windows that start there.
Their product is one short row. The complete row therefore changes by the end term of a short row, up to an error of second order.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected
open Axis

namespace Window
variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]

omit [CStarRing A] in
theorem row_short (U : Steps A) {d n : ℕ} (h : ∀ l, U l l = 1) (hn : n ≤ d+1) : row (truncate U d) 0 n = U 0 n := by
  induction n with
  | zero => rw [h,Window.row,product_empty _ le_rfl]
  | succ n ih =>
    rw [row_step _ (Nat.zero_le n),ih (by omega),truncate,Nat.max_eq_left (by omega),quotient,inv_mul_cancel_right]

omit [CStarRing A] in
/-- Two families of windows that differ only in the windows that start at the first site. -/
theorem row_common (U U' : Steps A) {d n : ℕ} (h : ∀ l, U l l = 1) (h' : ∀ l, U' l l = 1) (hU : ∀ l j, 1 ≤ l → U' l j = U l j) (hn : d+1 ≤ n) :
    ∃ V : unitary A, row (truncate U d) 0 n = V*U 0 (d+1) ∧ row (truncate U' d) 0 n = V*U' 0 (d+1) := by
  induction n,hn using Nat.le_induction with
  | base => exact ⟨1,by rw [row_short U h le_rfl,one_mul],by rw [row_short U' h' le_rfl,one_mul]⟩
  | succ n hn ih =>
    obtain ⟨V,h₁,h₂⟩ := ih
    refine ⟨truncate U d 0 n*V,by rw [row_step _ (Nat.zero_le n),h₁,mul_assoc],?_⟩
    rw [row_step _ (Nat.zero_le n),h₂,← mul_assoc]
    congr 2
    rw [truncate,truncate,quotient,quotient,hU _ _ (by omega),hU _ _ (by omega)]

end Window

section Unitary
variable {A : Type} [CStarAlgebra A]

/-- The first order term of a path of unitary elements can be replaced by its Hermitian part. -/
theorem first_order_herm {U V G : A} (hU : star U*U = 1) (hV : star V*V = 1) (hU₁ : ‖U‖ ≤ 1) (hV₁ : ‖star V‖ ≤ 1) (h₁ : ‖(1:A)‖ ≤ 1) {B ρ y : ℝ} (hG : ‖G‖ ≤ B)
    (hy : |y| ≤ 1) (h : ‖V-U*(1+(Complex.I*y:ℂ)•G)‖ ≤ ρ) : ‖V-U*(1+(Complex.I*y:ℂ)•Window.herm G)‖ ≤ (3+B)*ρ+B^2*y^2 := by
  let c : ℂ := Complex.I*y
  let N : A := 1+c•G
  let W : A := V-U*N
  have hB : 0 ≤ B := (norm_nonneg _).trans hG
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans h
  have hc : ‖c‖ = |y| := by rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have hc' : star c = -c := by simp [c]
  have hcc : c*c = -((y^2:ℝ):ℂ) := by
    simp only [c]
    push_cast
    calc _ = (Complex.I*Complex.I)*(y:ℂ)^2 := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have hN : ‖N‖ ≤ 1+B := (norm_add_le _ _).trans (add_le_add h₁ (by
    rw [norm_smul,hc]
    exact (mul_le_of_le_one_left (norm_nonneg _) hy).trans hG))
  have e₁ : star N*N = 1+c•(G-star G)+((y^2:ℝ):ℂ)•(star G*G) := by
    have k₁ : star N*N = 1+c•(G-star G)-(c*c)•(star G*G) := by
      simp only [N,star_add,star_one,star_smul,hc',add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,neg_mul]
      module
    rw [k₁,hcc,neg_smul,sub_neg_eq_add]
  have e₂ : (1:A) = star V*W+star N*N+star W*(U*N) := by
    have k₁ : star V = star N*star U+star W := by
      rw [← star_mul,← star_add]
      congr 1
      simp only [W]
      abel
    calc (1:A) = star V*(U*N+W) := by rw [← hV]; congr 1; simp only [W]; abel
      _ = star V*(U*N)+star V*W := mul_add _ _ _
      _ = (star N*star U+star W)*(U*N)+star V*W := by rw [← k₁]
      _ = star N*(star U*U)*N+star W*(U*N)+star V*W := by noncomm_ring
      _ = _ := by rw [hU,mul_one]; abel
  have e₃ : c•(G-star G) = -(((y^2:ℝ):ℂ)•(star G*G)+star V*W+star W*(U*N)) := by
    rw [e₁] at e₂
    have := sub_eq_zero.mpr e₂
    rw [eq_neg_iff_add_eq_zero]
    rw [← neg_eq_zero,← this]
    abel
  have hUN : ‖U*N‖ ≤ 1+B := (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hU₁).trans hN)
  have b₁ : ‖c•(G-star G)‖ ≤ B^2*y^2+ρ+ρ*(1+B) := by
    rw [e₃,norm_neg]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg y),mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg y)
      calc _ ≤ ‖star G‖*‖G‖ := norm_mul_le _ _
        _ ≤ B*B := by rw [norm_star]; gcongr
        _ = _ := (sq B).symm
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hV₁).trans h)
    · refine (norm_mul_le _ _).trans ?_
      rw [norm_star]
      exact mul_le_mul h hUN (norm_nonneg _) hρ
  have e₄ : V-U*(1+c•Window.herm G) = W+(2:ℂ)⁻¹•(U*(c•(G-star G))) := by
    have k₁ : c•Window.herm G = c•G-(2:ℂ)⁻¹•(c•(G-star G)) := by
      rw [Window.herm]
      module
    rw [k₁]
    simp only [W,N]
    rw [← mul_smul_comm]
    noncomm_ring
  change ‖V-U*(1+c•Window.herm G)‖ ≤ _
  rw [e₄]
  refine (norm_add_le _ _).trans ?_
  have b₂ : ‖(2:ℂ)⁻¹•(U*(c•(G-star G)))‖ ≤ 2⁻¹*(B^2*y^2+ρ+ρ*(1+B)) := by
    rw [norm_smul,norm_inv,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hU₁).trans b₁)) (by norm_num)
  have b₃ : 0 ≤ B^2*y^2 := by positivity
  have b₄ : 0 ≤ ρ*B := by positivity
  have h' : ‖W‖ ≤ ρ := h
  linarith

end Unitary

namespace Cartesian.Family

variable {ι α : Type} [Fintype α] [DecidableEq α]
variable {F : Family ι (Mat α)} {t : Finset ι} {m l k n L r p s d : ℕ} {K b u : ℝ}

open Kpz.Yangian.Corrected.Symmetric Fundamental
variable [DecidableEq ι] {i : ι} [Nonempty α]

/-- The constant of the first order expansion of a row. -/
def markCost (L p : ℕ) (K : ℝ) : ℝ :=
  let E := fun K => 2*Real.exp (4*budget L K)*(Real.exp (4*budget L K)^2+1)
  let v := 2*variationCost L K
  (3+v)*(E (2*K)+2+E K*(1+v)+(8+480*p))+v^2

theorem markCost_nonneg (L p : ℕ) (K : ℝ) : 0 ≤ markCost L p K := by
  have := variationCost_nonneg L K
  unfold markCost
  positivity

/-- Rescaling a correction at the first site changes the complete row by its end term, up to an error of second order. -/
theorem Tested.marked_row (h : F.Tested t r) (hw : F.Windows t L K) (hR : Ready L K b p s) (hR' : Ready L (2*K) b p s) (hs : 4 ≤ s) (hu : |u| ≤ 1/2) (hub : |u| ≤ b/2)
    (hi : F.lo i = 0) (hi' : F.hi i = 1) (hd : 1+2*p*r ≤ d) (hL : d+1 ≤ L) (hn : d+1 ≤ n) {y : ℝ} (hy : |y| ≤ 1) (hc : |1+y| ≤ 2) :
    ‖(((h.rescale i (1+y)).intervals (hw.rescale i hc) hR').whole hu d 0 n : PairM (SymIdx 2 s) α)-
      ((h.intervals hw hR).whole hu d 0 n : PairM (SymIdx 2 s) α)*(1+(Complex.I*y:ℂ)•F.entrance t p s d 0 u i)‖ ≤ markCost L p K*(y^2+1/(s:ℝ)^p) := by
  let I₁ := h.intervals hw hR
  let I₂ := (h.rescale i (1+y)).intervals (hw.rescale i hc) hR'
  let c : ℂ := Complex.I*y
  let v := 2*variationCost L K
  have hv : 0 ≤ v := mul_nonneg (by norm_num) (variationCost_nonneg L K)
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have hb := hR.positive
  have hub' : ‖(u:ℂ)‖ < b := by rw [Complex.norm_real,Real.norm_eq_abs]; linarith
  have hu' : ‖(u:ℂ)‖ ≤ 1/2 := by rwa [Complex.norm_real,Real.norm_eq_abs]
  have hub₂ : ‖(u:ℂ)‖ ≤ b/2 := by rwa [Complex.norm_real,Real.norm_eq_abs]
  have hcn : ‖c‖ = |y| := by rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  obtain ⟨V,h₁,h₂⟩ := Window.row_common (I₁.realRows hu) (I₂.realRows hu) (d:=d) (n:=n) (I₁.empty hu) (I₂.empty hu) (fun l j hl => by
    refine Subtype.ext ?_
    change (if l < j ∧ j-l ≤ L then polished ((F.rescale i (1+y)).stepSeries t l j (fun _ => 1)) p s else fun _ => 1) (u:ℂ) =
      (if l < j ∧ j-l ≤ L then polished (F.stepSeries t l j (fun _ => 1)) p s else fun _ => 1) (u:ℂ)
    rw [rescale_away F t (1+y) (i:=i) (m:=l) (n:=j) (by
      intro hh
      have := (mem_filter.mp hh).2
      omega)]) hn
  let U : PairM (SymIdx 2 s) α := I₁.realRows hu 0 (d+1)
  let U' : PairM (SymIdx 2 s) α := I₂.realRows hu 0 (d+1)
  let M := F.model t p s 0 (d+1) u
  let M' := (F.rescale i (1+y)).model t p s 0 (d+1) u
  let G₁ := F.incoming t p s 0 (d+1) u i (-Complex.I)
  let G := F.incoming t p s 0 (0+d) u i (-Complex.I)
  let E := fun K => 2*Real.exp (4*budget L K)*(Real.exp (4*budget L K)^2+1)
  have hE (K : ℝ) : 0 ≤ E K := by positivity
  have hone : ‖(1 : PairM (SymIdx 2 s) α)‖ ≤ 1 := norm_one.le
  have q₁ : ‖U-M‖ ≤ E K/(s:ℝ)^p := (I₁.valid 0 (d+1) (by omega) (by omega)).close u hu'
  have q₂ : ‖U'-M'‖ ≤ E (2*K)/(s:ℝ)^p := (I₂.valid 0 (d+1) (by omega) (by omega)).close u hu'
  have q₃ : ‖M'-M*(1+c•G₁)‖ ≤ 2*y^2 := h.expansion hw hR hs (Nat.zero_le _) (by omega) i hub' hy
  have q₄ : ‖G₁-G‖ ≤ (8+480*p)/(s:ℝ)^p := h.incoming_local hw hR hs hub₂ (by omega) (by simp) (by omega) (by omega) (by omega) (by omega)
  have hsmall (x : ℝ) (hx : 0 ≤ x) : 2*x/s ≤ 2*x := div_le_self (by positivity) hs'
  have q₅ : ‖G₁‖ ≤ v := ((h.end_cost hw hR hs (Nat.zero_le _) (by omega) i (c:=-Complex.I) (by simp) hub').1).trans (hsmall _ (variationCost_nonneg L K))
  have q₆ : ‖G‖ ≤ v := ((h.end_cost hw hR hs (Nat.zero_le _) (by omega) i (c:=-Complex.I) (by simp) hub').1).trans (hsmall _ (variationCost_nonneg L K))
  have hU : star U*U = 1 := Unitary.coe_star_mul_self _
  have hU' : star U'*U' = 1 := Unitary.coe_star_mul_self _
  have hU₁ : ‖U‖ ≤ 1 := (CStarRing.norm_coe_unitary _).le
  have hU₂ : ‖star U'‖ ≤ 1 := by rw [norm_star]; exact (CStarRing.norm_coe_unitary _).le
  let σ := 1/(s:ℝ)^p
  have hσ : 0 ≤ σ := by positivity
  let C := E (2*K)+2+E K*(1+v)+(8+480*p)
  have hsc (X : PairM (SymIdx 2 s) α) : ‖c•X‖ ≤ ‖X‖ := by
    rw [norm_smul,hcn]
    exact mul_le_of_le_one_left (norm_nonneg _) hy
  have q₇ : ‖U'-U*(1+c•G)‖ ≤ C*(y^2+σ) := by
    have e₁ : U'-U*(1+c•G) = (U'-M')+(M'-M*(1+c•G₁))-(U-M)*(1+c•G₁)+U*(c•(G₁-G)) := by
      rw [smul_sub]
      generalize c•G₁ = X
      generalize c•G = Y
      noncomm_ring
    have b₁ : ‖(U-M)*(1+c•G₁)‖ ≤ E K/(s:ℝ)^p*(1+v) := (norm_mul_le _ _).trans (mul_le_mul q₁
      ((norm_add_le _ _).trans (add_le_add hone ((hsc _).trans q₅))) (norm_nonneg _) (div_nonneg (hE K) (by positivity)))
    have b₂ : ‖U*(c•(G₁-G))‖ ≤ (8+480*p)/(s:ℝ)^p := (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hU₁).trans ((hsc _).trans q₄))
    rw [e₁]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add q₂ q₃)) b₁)) b₂).trans ?_)
    have d₁ (x : ℝ) : x/(s:ℝ)^p = x*σ := by rw [mul_one_div]
    rw [d₁,d₁,d₁]
    have a₁ := mul_nonneg (hE (2*K)) (sq_nonneg y)
    have a₂ := mul_nonneg (mul_nonneg (hE K) (add_nonneg zero_le_one hv)) (sq_nonneg y)
    have a₃ : 0 ≤ (8+480*(p:ℝ))*y^2 := by positivity
    simp only [C]
    linarith
  have q₈ := first_order_herm hU hU' hU₁ hU₂ hone q₆ hy q₇
  have e₂ : ((I₂.whole hu d 0 n : PairM (SymIdx 2 s) α)-(I₁.whole hu d 0 n : PairM (SymIdx 2 s) α)*(1+c•F.entrance t p s d 0 u i)) =
      (V : PairM (SymIdx 2 s) α)*(U'-U*(1+c•Window.herm G)) := by
    rw [Intervals.whole,Intervals.whole,h₁,h₂,Submonoid.coe_mul,Submonoid.coe_mul,mul_sub,mul_assoc]
    rfl
  change ‖((I₂.whole hu d 0 n : PairM (SymIdx 2 s) α)-(I₁.whole hu d 0 n : PairM (SymIdx 2 s) α)*(1+c•F.entrance t p s d 0 u i))‖ ≤ _
  rw [e₂,CStarRing.norm_coe_unitary_mul]
  refine q₈.trans ?_
  change _ ≤ ((3+v)*C+v^2)*(y^2+σ)
  have a₄ : 0 ≤ v^2*σ := by positivity
  linarith

end Cartesian.Family

end Kpz.Yangian.Corrected
