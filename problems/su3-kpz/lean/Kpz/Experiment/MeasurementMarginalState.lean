import Kpz.Experiment.MeasurementRecord
import Kpz.Experiment.MeasurementProjectors

/-! Partial sums of Lüders histories in the normalized tracial state. -/
noncomputable section
open Matrix Finset MeasureTheory
open scoped ComplexOrder
namespace Kpz.Experiment
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype α]

/-- The density matrix of the normalized trace. -/
def traceDensity (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℂ :=
  (Fintype.card ι : ℝ)⁻¹ • (1 : Matrix ι ι ℂ)

lemma traceDensity_pos : (traceDensity ι).PosSemidef := Matrix.PosSemidef.one.smul (by positivity)

lemma traceDensity_trace : (trace (traceDensity ι)).re=1 := by
  simp [traceDensity, Matrix.trace_one,Complex.real_smul, Fintype.card_ne_zero]

def historyState (P : α → Matrix ι ι ℂ) {m : ℕ} (V : Fin m → Matrix ι ι ℂ)
    (a : Fin (m+1) → α) := let K := recordKraus P m V a; K * traceDensity ι * Kᴴ

private def post (U X : Matrix ι ι ℂ) := U * X * Uᴴ

private lemma post_sum {β : Type*} [Fintype β] (U : Matrix ι ι ℂ) (X : β → Matrix ι ι ℂ) :
    ∑ a, post U (X a) = post U (∑ a, X a) := by
  simp [post,Finset.mul_sum,Finset.sum_mul]

private lemma state_snoc (P : α → Matrix ι ι ℂ) {m : ℕ} (V : Fin (m+1) → Matrix ι ι ℂ)
    (b : α) (a : Fin (m+1) → α) :
    historyState P V (Fin.snoc a b) =
      post (P b * V (Fin.last m)) (historyState P (fun i => V i.castSucc) a) := by
  simp [historyState,recordKraus,post,Fin.snoc_last,Fin.snoc_castSucc,Matrix.mul_assoc]

private lemma state_initial (P : α → Matrix ι ι ℂ) (hP : ∀ b, P b * (P b)ᴴ = P b)
    (b : α) : post (P b) (traceDensity ι) = (Fintype.card ι : ℝ)⁻¹ • P b := by
  simp [post,traceDensity, Matrix.mul_smul, Matrix.smul_mul, hP]

private lemma post_tracial (P U : Matrix ι ι ℂ) (hU : U * Uᴴ = 1) (hP : P*Pᴴ=P) :
    post (P*U) (traceDensity ι) = (Fintype.card ι : ℝ)⁻¹ • P := by
  simp only [post,traceDensity,Matrix.mul_smul,mul_one,Matrix.smul_mul,conjTranspose_mul]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc U,hU,one_mul,hP]

private lemma sum_historyState (P : α → Matrix ι ι ℂ) (hP : ∀ b, P b * (P b)ᴴ = P b)
    (hs : ∑ b, P b = 1) {m : ℕ} (V : Fin m → Matrix ι ι ℂ) (hV : ∀ i, V i * (V i)ᴴ=1) :
    ∑ a, historyState P V a = traceDensity ι := by
  induction m with
  | zero =>
    let e := Equiv.funUnique (Fin 1) α
    calc _ = ∑ b, post (P b) (traceDensity ι) := e.sum_comp _
         _ = _ := by simp only [state_initial P hP,← Finset.smul_sum,hs]; rfl
  | succ m ih =>
    let e := Fin.snocEquiv (fun _ : Fin (m+2) => α)
    rw [← e.sum_comp (fun a => historyState P V a),Fintype.sum_prod_type]
    change ∑ b, ∑ a, historyState P V (Fin.snoc a b) = _
    simp only [state_snoc,post_sum,ih _ (fun i => hV i.castSucc),post_tracial _ _ (hV _) (hP _),
      ← Finset.smul_sum,hs]
    rfl

private lemma sum_historyState_end [DecidableEq α]
    (P : α → Matrix ι ι ℂ) (hP : ∀ b, P b * (P b)ᴴ = P b) (hs : ∑ b, P b = 1)
    {m : ℕ} (V : Fin m → Matrix ι ι ℂ) (hV : ∀ i, V i * (V i)ᴴ=1) (b : α) :
    (∑ a, if a (Fin.last m)=b then historyState P V a else 0) =
      (Fintype.card ι : ℝ)⁻¹ • P b := by
  cases m with
  | zero =>
    let e := Equiv.funUnique (Fin 1) α
    calc _ = ∑ c, if c=b then post (P c) (traceDensity ι) else 0 := e.sum_comp _
         _ = _ := by simp [state_initial P hP]
  | succ m =>
    let e := Fin.snocEquiv (fun _ : Fin (m+2) => α)
    rw [← e.sum_comp (fun a => if a (Fin.last (m+1))=b then historyState P V a else 0),Fintype.sum_prod_type]
    simp only [e,Fin.snocEquiv_apply,Fin.snoc_last,state_snoc]
    rw [Finset.sum_eq_single b]
    · simp only [ite_true,post_sum,sum_historyState P hP hs _ (fun i => hV i.castSucc)]
      exact post_tracial _ _ (hV _) (hP _)
    · intro c _ hc; simp [hc]
    · simp

/-- Joint Born weight of two adjacent outcomes, with all other measurements discarded. -/
def adjacentWeight (P : α → Matrix ι ι ℂ) (W : Matrix ι ι ℂ) (b c : α) :=
  (trace (post (P c*W) ((Fintype.card ι : ℝ)⁻¹ • P b))).re

private lemma sum_snoc_weight (P : α → Matrix ι ι ℂ) (ht : ∀ b, (P b)ᴴ * P b = P b)
    (hs : ∑ b, P b = 1) {m : ℕ} (V : Fin (m+1) → Matrix ι ι ℂ) (hV : ∀ i, (V i)ᴴ * V i=1)
    (a : Fin (m+1) → α) :
    ∑ c, recordWeight (traceDensity ι) P V (Fin.snoc a c) =
      recordWeight (traceDensity ι) P (fun i => V i.castSucc) a := by
  let X := historyState P (fun i => V i.castSucc) a
  let U := V (Fin.last m)
  have e (c : α) : recordWeight (traceDensity ι) P V (Fin.snoc a c) =
      (trace (P c * post U X * (P c)ᴴ)).re := by
    change (trace (historyState P V (Fin.snoc a c))).re = _
    rw [state_snoc]; simp [post,Matrix.mul_assoc,X,U]
  simp_rw [e]
  rw [←Complex.re_sum,trace_projective_sum P ht hs]
  change (trace (U * X * Uᴴ)).re = (trace X).re
  rw [Matrix.trace_mul_cycle,show Uᴴ*U=1 from hV _,one_mul]

/-- Summing an arbitrary payoff depending on one consecutive pair of outcomes gives exactly its
one-step Born expectation. -/
theorem sum_record_adjacent (P : α → Matrix ι ι ℂ)
    (ht : ∀ b, (P b)ᴴ * P b = P b) (hp : ∀ b, P b * (P b)ᴴ=P b) (hs : ∑ b, P b=1)
    {m : ℕ} (V : Fin m → Matrix ι ι ℂ) (hl : ∀ i, (V i)ᴴ*V i=1) (hr : ∀ i, V i*(V i)ᴴ=1)
    (i : Fin m) (f : α → α → ℝ) :
    (∑ a, recordWeight (traceDensity ι) P V a * f (a i.castSucc) (a i.succ)) =
      ∑ b, ∑ c, adjacentWeight P (V i) b c * f b c := by
  classical
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    let e := Fin.snocEquiv (fun _ : Fin (m+2) => α)
    rw [←e.sum_comp (fun a => recordWeight (traceDensity ι) P V a * f (a i.castSucc) (a i.succ)), Fintype.sum_prod_type]
    induction i using Fin.lastCases with
    | cast j =>
      have hs' (a : Fin (m+1) → α) (c : α) :
          (Fin.snoc (α := fun _ : Fin (m+2) => α) a c) j.castSucc.castSucc = a j.castSucc ∧
          (Fin.snoc (α := fun _ : Fin (m+2) => α) a c) j.castSucc.succ = a j.succ := by simp only [Fin.succ_castSucc,Fin.snoc_castSucc, and_self]
      simp only [e,Fin.snocEquiv_apply,(hs' _ _).1,(hs' _ _).2]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul,sum_snoc_weight P ht hs V hl]
      exact ih _ (fun j=>hl j.castSucc) (fun j=>hr j.castSucc) j
    | last =>
      let V' := fun j : Fin m => V j.castSucc
      let W := V (Fin.last m)
      let X := historyState P V'
      have he (a : Fin (m+1) → α) (c : α) :
          recordWeight (traceDensity ι) P V (Fin.snoc a c) =
            (trace (post (P c*W) (X a))).re := congrArg (fun B : Matrix ι ι ℂ => (trace B).re) (state_snoc P V c a)
      simp only [e,Fin.snocEquiv_apply,Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last,he]
      rw [Finset.sum_comm (f:=fun b c => adjacentWeight P W b c * f b c)]
      apply Finset.sum_congr rfl; intro c _
      have hw (a : Fin (m+1) → α) : (trace (post (P c*W) (X a))).re * f (a (Fin.last m)) c =
          ∑ b, (trace (post (P c*W) (if a (Fin.last m)=b then X a else 0))).re * f b c := by
        symm; rw [Finset.sum_eq_single (a (Fin.last m))]
        · simp
        · intro b _ hb; simp [Ne.symm hb,post]
        · simp
      simp_rw [hw]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      rw [←Finset.sum_mul,←Complex.re_sum,←Matrix.trace_sum,post_sum]
      congr 3
      exact congrArg (post (P c * W)) (sum_historyState_end P hp hs V' (fun j=>hr j.castSucc) b)

end Kpz.Experiment
