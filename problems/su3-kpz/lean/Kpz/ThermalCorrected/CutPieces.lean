import Kpz.ThermalCorrected.RowCut
import Kpz.ThermalCorrected.GibbsStability

/-!
# The local parts of a projection at a cut

The projection of an operator on the past or on the future of a cut is
written as a sum of operators near the cut. Two of them are almost orthogonal to the future or to the past
of the cut, and a further one is almost orthogonal to the side on which
the operator is known to be small. All errors are bounded by powers of one small parameter.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace
namespace Kpz.ThermalCorrected
open StringAtlas

section Orthogonal
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H K : Matrix ι ι ℂ} {β : ℝ} {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}

/-- An operator without a projection is orthogonal to the image in the changed state. -/
theorem shifted_orthogonal (hE : Mean H β E) (hH : Hᴴ = H) {F y : Matrix ι ι ℂ} (hF : E F = F) (hy : E y = 0) :
    gibbs K β (Fᴴ*(y*shift H K β)) = 0 := by
  have h₁ : gibbs H β (Fᴴ*y) = 0 := by
    conv_lhs => rw [← hF]
    rw [hE.symmetric,hy,Matrix.mul_zero,gibbs,Matrix.mul_zero,trace_zero,zero_div]
  rw [← Matrix.mul_assoc,gibbs_shift hH,h₁,mul_zero]

/-- A small change of an operator in a pairing. -/
theorem pairing_near (hK : Kᴴ = K) {F X Y : Matrix ι ι ℂ} {a κ : ℝ} (h : ‖gibbs K β (Fᴴ*X)‖ ≤ κ*‖F‖) (hX : ‖Y-X‖ ≤ a) :
    ‖gibbs K β (Fᴴ*Y)‖ ≤ (κ+a)*‖F‖ := by
  have h₁ : gibbs K β (Fᴴ*Y) = gibbs K β (Fᴴ*X)+gibbs K β (Fᴴ*(Y-X)) := by
    rw [← gibbs_add K,← Matrix.mul_add,add_sub_cancel]
  rw [h₁,add_mul]
  refine (norm_add_le _ _).trans (add_le_add h ((norm_gibbs_le _ _ _ hK).trans ((norm_mul_le _ _).trans ?_)))
  rw [l2_opNorm_conjTranspose,mul_comm]
  exact mul_le_mul_of_nonneg_right hX (norm_nonneg _)

theorem thermalNorm_near (hK : Kᴴ = K) {X Y : Matrix ι ι ℂ} {a : ℝ} (hX : ‖Y-X‖ ≤ a) : thermalNorm K β Y ≤ thermalNorm K β X+a := by
  have h₁ : Y = X+(Y-X) := (add_sub_cancel _ _).symm
  conv_lhs => rw [h₁]
  exact (thermalNorm_add K β _ _ hK).trans (add_le_add le_rfl ((thermalNorm_le K β _ hK).trans hX))

omit [Nonempty ι] in
/-- The error when both changes of the state are replaced by local operators. -/
theorem change_near (hE : Mean H β E) {y S S' G G' : Matrix ι ι ℂ} {P c τ : ℝ} (hy : ‖y‖ ≤ P) (hG : ‖G‖ ≤ c) (hS' : ‖S'‖ ≤ 2*c)
    (hS : ‖S-G‖ ≤ c*τ) (hS₁ : ‖S'-G'‖ ≤ c*τ) : ‖E (y*G)*G'-E (y*S)*S'‖ ≤ 3*c^2*P*τ := by
  have hP : 0 ≤ P := (norm_nonneg _).trans hy
  have hc : 0 ≤ c := (norm_nonneg _).trans hG
  have hτ : 0 ≤ c*τ := (norm_nonneg _).trans hS
  have h₁ : E (y*G)*G'-E (y*S)*S' = -(E (y*G)*(S'-G')+E (y*(S-G))*S') := by
    rw [Matrix.mul_sub y,map_sub,Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [h₁,norm_neg]
  have h₂ : ‖E (y*G)‖ ≤ P*c := (hE.contraction _).trans ((norm_mul_le _ _).trans (mul_le_mul hy hG (norm_nonneg _) hP))
  have h₃ : ‖E (y*(S-G))‖ ≤ P*(c*τ) := (hE.contraction _).trans ((norm_mul_le _ _).trans (mul_le_mul hy hS (norm_nonneg _) hP))
  refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans (mul_le_mul h₂ hS₁ (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul h₃ hS' (norm_nonneg _) (by positivity)))).trans_eq ?_)
  ring

end Orthogonal

section Pieces
variable {d k l : ℕ} [NeZero d] {S₁ J₁ : Triple (Mat (Cfg d k))} {S₂ J₂ : Triple (Mat (Cfg d l))} {J₀ : Triple (Mat (Cfg d k × Cfg d l))}
  {W₁ : StringAtlas S₁ J₁} {W₂ : StringAtlas S₂ J₂} {W : StringAtlas (Spin.pairSpin S₁ S₂) J₀} {K : ℝ} {h : ℕ} {C : ℝ}

/-- The local parts of the projection on one side of a cut, if the other side is known. -/
structure Pieces {x : Frame W₁ W₂ W K h C} {p : Sensor S₁ S₂} {n : ℕ} {H : Joint x.α d (n+1)} {β : ℝ} (S : Sides x p H β) (E : Joint x.α d (n+1))
    (b : Bool) (lo hi : ℕ) (c P ρ u : ℝ) (y Y Z₁ Z₂ N t Y' : Joint x.α d (n+1)) : Prop where
  total : Y' = Z₁+Z₂+N+t+Y
  box₁ : Z₁ ∈ box x.α d (n+1) lo hi
  box₂ : Z₂ ∈ box x.α d (n+1) lo hi
  box₃ : N+Y ∈ box x.α d (n+1) lo hi
  box₄ : Y' ∈ box x.α d (n+1) lo hi
  norm₁ : ‖Z₁‖ ≤ c*P/ρ^2
  norm₂ : ‖Z₂‖ ≤ c*P/ρ^2
  norm₃ : ‖N‖ ≤ c*P
  norm₄ : ‖Y'‖ ≤ c*P
  size₁ : thermalNorm E β Z₁ ≤ c*(u+P*ρ^4)
  size₂ : thermalNorm E β Z₂ ≤ c*(u+P*ρ^4)
  size₃ : thermalNorm E β N ≤ c*(u+P*ρ^4)
  size₄ : thermalNorm E β t ≤ c*(P*ρ)
  far : ∀ F, S.far F = F → ‖gibbs E β (Fᴴ*Z₁)‖ ≤ c*(P*ρ^6)*‖F‖
  past : ∀ F, S.past F = F → ‖gibbs E β (Fᴴ*Z₂)‖ ≤ c*(P*ρ^6)*‖F‖
  known : ∀ F, S.side K h C b F = F → ‖gibbs E β (Fᴴ*N)‖ ≤ c*(P*ρ^8)*‖F‖
  rest : ∀ F, S.side K h C (!b) F = F → ‖gibbs E β (Fᴴ*(y-Y'))‖ ≤ c*(P*ρ^8)*‖F‖

variable (W₁ W₂ W K h C) (η : Bond d) (p : Sensor S₁ S₂)

/-- The projection on the second side is a sum of local parts. -/
theorem exists_pieces (hC : 0 ≤ C) (hK : 0 ≤ K) (β B : ℝ) (m : ℕ) {q : ℝ} (hq : 1 < q) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (x : Frame W₁ W₂ W K h C), c*Real.sqrt x.δ ≤ 1 → ∀ {n o : ℕ} (ho : o+(k+l) ≤ n+1) (hm : k+l ≤ m) {Q : Joint x.α d (n+1)}
      (hQ : EndTurn x p o m Q) {V : Joint x.α d (n+1)}, Vᴴ = V → OnSites (between (n+1) o (o+m)) V → ‖V‖ ≤ B →
      ∀ (j r : ℕ) (b : Bool) {y Y : Joint x.α d (n+1)} {P ρ e a v μ κ w : ℝ}, 0 < ρ → ρ ≤ 1 → 1 ≤ P → κ ≤ ρ^8 → (1/q)^j ≤ ρ^8 → x.δ^h ≤ ρ^8 →
        w+e+a+(x.δ+v)*μ ≤ P → y ∈ box x.α d (n+1) (o-r) (o+m+r) → ‖y‖ ≤ P → ‖Y‖ ≤ P →
        Remainder (cutEnergy η x.α V) β ((cutSides W₁ W₂ W K h C η p x ho hm hQ β).side K h C b) κ w y Y → 0 ≤ κ →
        thermalNorm (cutEnergy η x.α V) β y ≤ μ →
        thermalNorm (reference η x.α n o (o+m)) β ((cutSides W₁ W₂ W K h C η p x ho hm hQ β).side K h C (!b)
          (y*shift (cutEnergy η x.α V) (reference η x.α n o (o+m)) β)) ≤ e →
        (∀ i j, thermalNorm (cutEnergy η x.α V) β ⁅auxHom x.α (Cfg d (n+1)) (x.G.at' 0 i j),y⁆ ≤ a) →
        (∀ i j, ‖⁅auxHom x.α (Cfg d (n+1)) (x.G.at' 0 i j),V⁆‖ ≤ v) →
        ∃ Z₁ Z₂ N t Y' : Joint x.α d (n+1), Pieces (cutSides W₁ W₂ W K h C η p x ho hm hQ β) (cutEnergy η x.α V) b (o-(r+j+2)) (o+m+(r+j+2))
          c P ρ (w+e+a+(x.δ+v)*μ) y Y Z₁ Z₂ N t Y' := by
  obtain ⟨c₀,hc₀,h₀⟩ := chain_exchange W₁ W₂ W K h C η p hC hK β B m hq
  obtain ⟨c₁,hc₁,h₁⟩ := cut_close η β B m hq
  let c₂ := c₀+c₁
  have hc₂ : 1 ≤ c₂ := by simp only [c₂]; linarith
  have e₀ : c₀ ≤ c₂ := by simp only [c₂]; linarith
  have e₁ : c₁ ≤ c₂ := by simp only [c₂]; linarith
  clear_value c₂
  have hs : c₂ ≤ c₂^2 := by nlinarith
  refine ⟨12*c₂^2,by linarith,fun x hx {n o} ho hm {Q} hQ {V} hV hVs hVn j r b {y Y P ρ e a v μ κ w} hρ hρ₁ hP hκρ hj hδh hu hyb hy hY hR hκ hμ
    he ha hv => ?_⟩
  obtain ⟨hS,hE⟩ := h₀ x ((mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)).trans hx) ho hm hQ hV hVs hVn
  obtain ⟨g₁,g₂,g₃,g₄,-,-⟩ := (h₁ (n:=n) (α:=x.α) (o:=o) hV hVs hVn).2 j
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have hδ := x.pos
  have p₁ : ρ^8 ≤ 1 := pow_le_one₀ hρ.le hρ₁
  have p₂ : ρ^8 ≤ ρ^6 := pow_le_pow_of_le_one hρ.le hρ₁ (by omega)
  have p₃ : ρ^6 ≤ ρ^4 := pow_le_pow_of_le_one hρ.le hρ₁ (by omega)
  have p₄ : ρ^4 ≤ ρ := by simpa using pow_le_pow_of_le_one hρ.le hρ₁ (show 1 ≤ 4 by omega)
  obtain ⟨y₁,y₂,t₀,N₀,f₁,f₂,f₃,f₄,f₅,f₆,f₇,f₈,f₉,f₁₀,f₁₁,f₁₂,f₁₃⟩ := hE j r b (ν:=c₂*P*ρ^4) (z:=ρ^2) hyb hy hY
    (by
      have := mul_le_mul e₀ (hj.trans (p₂.trans p₃)) (by positivity) (by linarith)
      calc P*(c₀*(1/q)^j) ≤ P*(c₂*ρ^4) := mul_le_mul_of_nonneg_left this hP₀.le
        _ = _ := by ring) hR hκ
    (by
      calc c₀*P*κ ≤ c₂^2*(P*P)*ρ^8 := by
            have k₁ : P ≤ P*P := le_mul_of_one_le_left hP₀.le hP
            have k₂ : c₀ ≤ c₂^2 := e₀.trans hs
            gcongr
        _ = _ := by ring) hμ he ha hv (by positivity) (pow_le_one₀ hρ.le hρ₁)
    (by
      calc c₀*P*x.δ^h ≤ c₂*P*ρ^6 := by
            have := hδh.trans p₂
            gcongr
        _ = _ := by ring)
  let S := cutSides W₁ W₂ W K h C η p x ho hm hQ β
  let E := cutEnergy η x.α V
  let H := reference η x.α n o (o+m)
  let G := nearShift η x.α o (o+m) β V j
  let G' := nearShift' η x.α o (o+m) β V j
  let u := w+e+a+(x.δ+v)*μ
  have hEh : Eᴴ = E := hS.herm'
  have hw : 0 ≤ w := (thermalNorm_nonneg _ _ _).trans hR.size
  have hwu : w ≤ u := by
    have k₁ : 0 ≤ e := (thermalNorm_nonneg _ _ _).trans he
    have k₂ : 0 ≤ a := (thermalNorm_nonneg _ _ _).trans (ha 0 0)
    have k₃ : 0 ≤ v := (norm_nonneg _).trans (hv 0 0)
    have k₄ : 0 ≤ μ := (thermalNorm_nonneg _ _ _).trans hμ
    have : 0 ≤ (x.δ+v)*μ := by positivity
    simp only [u]
    linarith
  have hu₀ : 0 ≤ u := hw.trans hwu
  have hG : ‖G‖ ≤ c₂ := g₁.trans e₁
  have hG' : ‖G'‖ ≤ c₂ := g₂.trans e₁
  have hsG : ‖shift E H β-G‖ ≤ c₂*ρ^8 := g₃.trans (mul_le_mul e₁ hj (by positivity) (by linarith))
  have hsG' : ‖shift H E β-G'‖ ≤ c₂*ρ^8 := g₄.trans (mul_le_mul e₁ hj (by positivity) (by linarith))
  have hs' : ‖shift H E β‖ ≤ 2*c₂ := by
    have k₁ : shift H E β = (shift H E β-G')+G' := (sub_add_cancel _ _).symm
    rw [k₁]
    refine (norm_add_le _ _).trans ?_
    have : c₂*ρ^8 ≤ c₂*1 := mul_le_mul_of_nonneg_left p₁ (by linarith)
    linarith
  have hnear (b' : Bool) : ‖S.side K h C b' (y*G)*G'-S.side K h C b' (y*shift E H β)*shift H E β‖ ≤ 3*c₂^2*P*ρ^8 :=
    change_near (S.isSide K h C b') hy hG hs' hsG hsG'
  have hZ (Z : Joint x.α d (n+1)) (hZ : ‖Z‖ ≤ c₀*P/ρ^2) : ‖Z*G'-Z*shift H E β‖ ≤ c₂^2*P*ρ^6 ∧ ‖Z*G'‖ ≤ c₂^2*P/ρ^2 := by
    have k₁ : ‖Z‖ ≤ c₂*P/ρ^2 := hZ.trans (by gcongr)
    constructor
    · rw [← Matrix.mul_sub,← norm_neg,← Matrix.mul_neg,neg_sub]
      refine (norm_mul_le _ _).trans ((mul_le_mul k₁ hsG' (norm_nonneg _) (by positivity)).trans_eq ?_)
      field_simp
    · refine (norm_mul_le _ _).trans ((mul_le_mul k₁ hG' (norm_nonneg _) (by positivity)).trans_eq ?_)
      ring
  obtain ⟨z₁,z₂⟩ := hZ y₁ f₄
  obtain ⟨z₃,z₄⟩ := hZ y₂ f₅
  let N := S.side K h C b (y*G)*G'-Y
  let Y' := S.side K h C (!b) (y*G)*G'
  let t := Y'-y₁*G'-y₂*G'-N-Y
  have hN : ‖N-N₀‖ ≤ 3*c₂^2*P*ρ^8 := by
    have k₁ : N-N₀ = S.side K h C b (y*G)*G'-S.side K h C b (y*shift E H β)*shift H E β := by
      rw [f₁₃]
      simp only [N,S,E,H]
      abel
    rw [k₁]
    exact hnear b
  have hside (b' : Bool) : ‖S.side K h C b' (y*G)*G'‖ ≤ c₂^2*P := by
    refine (norm_mul_le _ _).trans ((mul_le_mul (((S.isSide K h C b').contraction _).trans ((norm_mul_le _ _).trans
      (mul_le_mul hy hG (norm_nonneg _) hP₀.le))) hG' (norm_nonneg _) (by positivity)).trans_eq ?_)
    ring
  have hc₃ : 1 ≤ c₂^2 := hc₂.trans hs
  have hsize : c₀*(u+c₂*P*ρ^4) ≤ c₂^2*(u+P*ρ^4) := by
    have k₁ : c₀*u ≤ c₂^2*u := mul_le_mul_of_nonneg_right (e₀.trans hs) hu₀
    have k₂ : c₀*(c₂*(P*ρ^4)) ≤ c₂*(c₂*(P*ρ^4)) := mul_le_mul_of_nonneg_right e₀ (by positivity)
    linarith
  have hP₄ : 0 ≤ P*ρ^4 := by positivity
  have hP₆ : c₂^2*P*ρ^6 ≤ c₂^2*(P*ρ^4) := by rw [mul_assoc]; gcongr
  have hP₈ : c₂^2*P*ρ^8 ≤ c₂^2*(P*ρ^6) := by rw [mul_assoc]; gcongr
  have hbG : G ∈ box x.α d (n+1) (o-(r+j+2)) (o+m+(r+j+2)) := box_mono (by omega) (by omega) (nearShift_box η hVs j)
  have hbG' : G' ∈ box x.α d (n+1) (o-(r+j+2)) (o+m+(r+j+2)) := box_mono (by omega) (by omega) (nearShift_box' η hVs j)
  have hbyG : y*G ∈ box x.α d (n+1) (o-(r+j+2)) (o+m+(r+j+2)) := OnSites.mul (box_mono (by omega) (by omega) hyb) hbG
  have hbs (b' : Bool) : S.side K h C b' (y*G)*G' ∈ box x.α d (n+1) (o-(r+j+2)) (o+m+(r+j+2)) := by
    refine OnSites.mul ?_ hbG'
    cases b'
    · exact future_box η x ho hm hQ β (by omega) (by omega) hbyG
    · exact past_box η x ho hm hQ β hbyG
  have ht₀ : c₀*(Real.sqrt (ρ^2)*(u+c₂*P*ρ^4)+c₂*P*ρ^4) ≤ 3*c₂^2*(P*ρ) := by
    rw [Real.sqrt_sq hρ.le]
    have k₁ : c₂*P*ρ^4 ≤ c₂*(P*ρ) := by rw [mul_assoc]; gcongr
    have k₂ : c₂*P*ρ^4 ≤ c₂*P := by
      refine mul_le_of_le_one_right (by positivity) (p₄.trans hρ₁)
    have k₃ : ρ*(u+c₂*P*ρ^4)+c₂*P*ρ^4 ≤ 3*c₂*(P*ρ) := by
      have k₄ : ρ*(u+c₂*P*ρ^4) ≤ ρ*(P+c₂*P) := mul_le_mul_of_nonneg_left (add_le_add hu k₂) hρ.le
      have k₅ : P*ρ ≤ c₂*(P*ρ) := le_mul_of_one_le_left (by positivity) hc₂
      linarith
    calc _ ≤ c₂*(3*c₂*(P*ρ)) := mul_le_mul e₀ k₃ (by positivity) (by linarith)
      _ = _ := by ring
  have ht : ‖t-t₀‖ ≤ 8*c₂^2*(P*ρ^6) := by
    have k₁ : t-t₀ = (Y'-S.side K h C (!b) (y*shift E H β)*shift H E β)-(y₁*G'-y₁*shift H E β)-(y₂*G'-y₂*shift H E β)-(N-N₀) := by
      have k₂ : S.side K h C (!b) (y*shift E H β)*shift H E β = y₁*shift H E β+y₂*shift H E β+t₀+N₀+Y := f₁
      rw [k₂]
      simp only [t]
      abel
    rw [k₁]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (hnear (!b)) z₁)) z₃)) hN).trans ?_)
    linarith
  have hP₁ : c₂^2*(P*ρ^6) ≤ c₂^2*(P*ρ) := by
    have := p₃.trans p₄
    gcongr
  have hP₂ : P*ρ^8 ≤ P*ρ^6 := by gcongr
  have hPc : P ≤ c₂^2*P := le_mul_of_one_le_left hP₀.le hc₃
  refine ⟨y₁*G',y₂*G',N,t,Y',⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simp only [t]
    abel
  · exact OnSites.mul f₆ hbG'
  · exact OnSites.mul f₇ hbG'
  · have k₁ : N+Y = S.side K h C b (y*G)*G' := sub_add_cancel _ _
    rw [k₁]
    exact hbs b
  · exact hbs (!b)
  · exact z₂.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hP₀.le) (by positivity))
  · exact z₄.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hP₀.le) (by positivity))
  · refine (norm_sub_le _ _).trans ((add_le_add (hside b) hY).trans ?_)
    linarith
  · refine (hside (!b)).trans ?_
    linarith
  · refine (thermalNorm_near hEh z₁).trans ((add_le_add (f₈.trans hsize) hP₆).trans ?_)
    change _ ≤ 12*c₂^2*(u+P*ρ^4)
    have k₁ : 0 ≤ c₂^2*u := by positivity
    have k₂ : 0 ≤ c₂^2*(P*ρ^4) := by positivity
    linarith
  · refine (thermalNorm_near hEh z₃).trans ((add_le_add (f₉.trans hsize) hP₆).trans ?_)
    change _ ≤ 12*c₂^2*(u+P*ρ^4)
    have k₁ : 0 ≤ c₂^2*u := by positivity
    have k₂ : 0 ≤ c₂^2*(P*ρ^4) := by positivity
    linarith
  · refine (thermalNorm_near hEh hN).trans ((add_le_add (f₁₁.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hwu _) (by linarith)).trans hsize)) le_rfl).trans ?_)
    change _ ≤ 12*c₂^2*(u+P*ρ^4)
    have k₁ : 0 ≤ c₂^2*u := by positivity
    have k₂ : c₂^2*(P*ρ^6) ≤ c₂^2*(P*ρ^4) := by gcongr
    have k₃ : 0 ≤ c₂^2*(P*ρ^4) := by positivity
    linarith
  · refine (thermalNorm_near hEh ht).trans ((add_le_add (f₁₀.trans ht₀) le_rfl).trans ?_)
    have k₁ : 0 ≤ c₂^2*(P*ρ) := by positivity
    linarith
  · intro F hF
    refine (pairing_near hEh (κ:=0) ?_ z₁).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    · rw [shifted_orthogonal S.isFar S.herm hF f₂,norm_zero,zero_mul]
    · have : 0 ≤ c₂^2*(P*ρ^6) := by positivity
      linarith
  · intro F hF
    refine (pairing_near hEh (κ:=0) ?_ z₃).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    · rw [shifted_orthogonal S.isPast S.herm hF f₃,norm_zero,zero_mul]
    · have : 0 ≤ c₂^2*(P*ρ^6) := by positivity
      linarith
  · intro F hF
    refine (pairing_near hEh (f₁₂ F hF) hN).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have k₁ : ρ^8 ≤ P*ρ^8 := le_mul_of_one_le_left (by positivity) hP
    have k₂ : P*ρ^8 ≤ c₂^2*(P*ρ^8) := le_mul_of_one_le_left (by positivity) hc₃
    linarith
  · intro F hF
    have k₁ : gibbs E β (Fᴴ*(y-S.side K h C (!b) (y*shift E H β)*shift H E β)) = 0 := by
      rw [Matrix.mul_sub,gibbs_sub,projection_orthogonal (S.isSide K h C (!b)) hS hF,sub_self]
    refine (pairing_near hEh (κ:=0) (a:=3*c₂^2*P*ρ^8) (by rw [k₁,norm_zero,zero_mul]) ?_).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    · have k₂ : y-Y'-(y-S.side K h C (!b) (y*shift E H β)*shift H E β) = -(Y'-S.side K h C (!b) (y*shift E H β)*shift H E β) := by abel
      rw [k₂,norm_neg]
      exact hnear (!b)
    · have : 0 ≤ c₂^2*(P*ρ^8) := by positivity
      linarith

end Pieces
end Kpz.ThermalCorrected
