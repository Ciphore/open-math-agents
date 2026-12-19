import OMAReductions.R_ComplexityTheory_P_eq_BPP_R5
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open Finset renaming univ → 𝒶,card_filter_add_card_filter_not → 𝓊,mem_univ → 𝓗,filter_insert → 𝓠,card_filter → 𝓥,mem_filter → 𝓧,sum_le_univ_sum_of_nonneg → 𝓻,sum_le_sum → 𝓼,sum_congr → 𝓽,sum_add_distrib → 𝓾,prod_insert → 𝓿,le_sup → 𝔀,induction_on → 𝔁,card_insert_of_notMem → 𝔂,card_equiv → 𝔃
open Fintype renaming card_bool → 𝓓,ofEquiv → 𝓩,prod_sum → 𝓺
open Function renaming update → 𝒦,iterate_zero_apply → 𝒿,iterate_succ_apply → 𝓅,update_of_ne → 𝓚,update_self → 𝓛,comp_def → 𝓣
open List renaming replicate → 𝒜,head?_cons → 𝒞,tail_cons → 𝒢,head?_nil → 𝒪,tail_nil → 𝒬,nil_append → 𝒰,replicate_succ → 𝒲,map → 𝒳,cons_append → 𝒴,append_nil → 𝒵,reverse_nil → 𝒷,replicate_zero → 𝒹,length_nil → 𝒻,length_reverse → 𝒽,reverse_reverse → 𝒾,ofFn → 𝓁,map_id → 𝓃,length_replicate → 𝓏,reverse_cons → 𝓔,reverse_replicate → 𝓜,length_append → 𝓨,getElem_ofFn → 𝓬,flatMap_cons → 𝓭,append_assoc → 𝓮,length_cons → 𝓯,ext_getElem → 𝓰,drop_zero → 𝓲,take_nil → 𝓳,drop_nil → 𝓴,take_zero → 𝔄,take_succ_cons → 𝔅,length_tail → 𝔇,getElem_take → 𝔈,getElem_drop → 𝔉,drop_succ_cons → 𝔊,drop_drop → 𝔍
open Nat renaming zero_add → 𝓂,add_zero → 𝓆,succ_mul → 𝓌,le_mul_of_pos_left → 𝓎,add_le_add_right → 𝓐,pow_le_pow_left → 𝓑,mul_le_mul_left → 𝓒,add_comm → 𝓖,succ_pos → 𝓢,mul_le_mul_right → 𝓦,pos_of_ne_zero → 𝓫,not_lt_zero → 𝓱,zero_mul → 𝓵,mul_comm → 𝓶,zero_le → 𝓷
open Option renaming isSome_some → 𝒥,isSome_none → 𝒩,getD_some → 𝒱,map_some → 𝓍,map_none → 𝓪
open Option.some renaming injEq → 𝓋
open Polynomial renaming C → 𝒯,X → 𝒸,eval_add → 𝓀,eval_mul → 𝓇,eval_C → 𝓈,eval_X → 𝓉,induction_on' → 𝓘,eval_monomial → 𝓙,eval_comp → 𝓹


namespace OMA.PEqBPPR5H1

open ComplexityTheory BitstringEncoding Turing Computability StateTransition

section Helpers

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using 𝓘                        with
  | add f g ihf ihg =>
      simp only [𝓀                  ]
      exact Nat.add_le_add ihf ihg
  | monomial n c =>
      simp only [𝓙                       ]
      exact 𝓒                   c (𝓑                   h n)

private def evalsToInTime_step {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) where
  steps := hrest.steps + 1
  evals_in_steps := by
    rw [𝓅                          ]
    change (flip bind f)^[hrest.steps] (f a) = c
    rw [hstep]
    exact hrest.evals_in_steps
  steps_le_m := 𝓐                    hrest.steps_le_m 1

private def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a c m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a c m₂ where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := le_trans h.steps_le_m hle

private lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
      rw [𝓅                          ]
      exact iterate_bind_none f n

private def pushList {K Λ σ : Type} (k : K) (l : List Bool)
    (q : TM2.Stmt (fun _ : K => Bool) Λ σ) : TM2.Stmt (fun _ : K => Bool) Λ σ :=
  l.foldl (fun acc b => .push k (fun _ => b) acc) q

private lemma stepAux_pushList {K Λ σ : Type} [DecidableEq K] (k : K) (l : List Bool)
    (q : TM2.Stmt (fun _ : K => Bool) Λ σ) (v : σ) (S : ∀ _ : K, List Bool) :
    TM2.stepAux (pushList k l q) v S =
      TM2.stepAux q v (𝒦               S k (l ++ S k)) := by
  induction l generalizing q with
  | nil => simp [pushList]
  | cons b t ih =>
      change TM2.stepAux (pushList k t (.push k (fun _ => b) q)) v S = _
      rw [ih (.push k (fun _ => b) q)]
      simp [TM2.stepAux]

private def pairEnc {α β : Type} (eα : α → List Bool) (eβ : β → List Bool) :
    α × β → List Bool :=
  fun p => delimit (eα p.1) ++ eβ p.2

private def unaryEnc : ℕ → List Bool := fun n => 𝒜              n true

private lemma bitEncode_listBool_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_listBool_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_listBool_length (w : List Bool) :
    (bitEncode w).length = 3 * w.length := by
  induction w with
  | nil => rfl
  | cons b t ih =>
      rw [bitEncode_listBool_cons]
      simp only [𝓯               , ih]
      omega

private lemma delimit_append (u v : List Bool) :
    delimit (u ++ v) = (u.flatMap fun b => [true, b]) ++ delimit v := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [delimit, ih]

private lemma delimit_bitEncode_cons (b : Bool) (t : List Bool) :
    delimit (bitEncode (b :: t)) =
      true :: true :: true :: b :: true :: false :: delimit (bitEncode t) := by
  rw [bitEncode_listBool_cons]
  rfl

end Helpers

section OutputLengthBound

private def stmtMaxPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxPushes q
  | .peek _ _ q => stmtMaxPushes q
  | .pop _ _ q => stmtMaxPushes q
  | .load _ q => stmtMaxPushes q
  | .branch _ q₁ q₂ => max (stmtMaxPushes q₁) (stmtMaxPushes q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih v (𝒦               S k' (f v :: S k'))
      by_cases hk : k = k'
      · subst hk; simp only [𝓛                   , 𝓯               ] at h1; omega
      · simp only [𝓚                     hk] at h1; omega
  | peek k' f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v (S k').head?) S
  | pop k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih (f v (S k').head?) (𝒦               S k' (S k').tail)
      by_cases hk : k = k'
      · subst hk; simp only [𝓛                   , 𝔇               ] at h1; omega
      · simp only [𝓚                     hk] at h1; omega
  | load f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [TM2.stepAux, stmtMaxPushes]
      cases f v
      · simp only [cond_false]; have := ih₂ v S; omega
      · simp only [cond_true]; have := ih₁ v S; omega
  | goto f => simp [TM2.stepAux, stmtMaxPushes]
  | halt => simp [TM2.stepAux, stmtMaxPushes]

private def maxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  𝒶.sup           fun l : tm.Λ => stmtMaxPushes (tm.m l)

private lemma stmtMaxPushes_le_maxPushes (tm : FinTM2) (l : tm.Λ) :
    stmtMaxPushes (tm.m l) ≤ maxPushes tm := by
  unfold maxPushes
  exact 𝔀             (f := fun l : tm.Λ => stmtMaxPushes (tm.m l)) (@𝓗               tm.Λ tm.ΛFin l)

private lemma iterate_step_stk_length_le (tm : FinTM2) (k : tm.K) :
    ∀ (steps : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[steps] (some c) = some c' →
      (c'.stk k).length ≤ (c.stk k).length + steps * maxPushes tm
  | 0, c, c', h => by
      simp only [𝒿                          , 𝓋                ] at h
      subst h; simp
  | steps + 1, ⟨cl, cv, cs⟩, c', h => by
      rw [𝓅                          ] at h
      change (flip bind tm.step)^[steps] (tm.step ⟨cl, cv, cs⟩) = some c' at h
      cases cl with
      | none =>
          have hstep : tm.step ⟨none, cv, cs⟩ = none := rfl
          rw [hstep, iterate_bind_none] at h; nomatch h
      | some l =>
          have hstep : tm.step ⟨some l, cv, cs⟩ = some (TM2.stepAux (tm.m l) cv cs) := rfl
          rw [hstep] at h
          have hih := iterate_step_stk_length_le tm k steps (TM2.stepAux (tm.m l) cv cs) c' h
          have hone := stepAux_stk_length_le (tm.m l) cv cs k
          have hmax := stmtMaxPushes_le_maxPushes tm l
          calc (c'.stk k).length
              ≤ ((TM2.stepAux (tm.m l) cv cs).stk k).length + steps * maxPushes tm := hih
            _ ≤ (cs k).length + stmtMaxPushes (tm.m l) + steps * maxPushes tm :=
                𝓐                    hone _
            _ ≤ (cs k).length + maxPushes tm + steps * maxPushes tm :=
                𝓐                    (Nat.add_le_add_left hmax _) _
            _ = (cs k).length + (steps + 1) * maxPushes tm := by rw [𝓌           ]; omega

private lemma initList_stk_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  unfold initList; dsimp only; split_ifs with hk
  · cases hk; exact le_rfl
  · exact 𝓷           _

private noncomputable def outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ :=
  𝒸            + h.time * 𝒯            (maxPushes h.tm)

private lemma output_length_le_outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) (a : α) :
    (eβ (f a)).length ≤ (outputPoly h).eval (eα a).length := by
  have hout := h.outputsFun a
  have hlen := iterate_step_stk_length_le h.tm h.tm.k₁ hout.steps
    (initList h.tm (𝒳        h.inputAlphabet.invFun (eα a)))
    (haltList h.tm (𝒳        h.outputAlphabet.invFun (eβ (f a))))
    hout.evals_in_steps
  have hhalt : ((haltList h.tm (𝒳        h.outputAlphabet.invFun (eβ (f a)))).stk h.tm.k₁).length =
      (eβ (f a)).length := by simp [haltList]
  have hinit : ((initList h.tm (𝒳        h.inputAlphabet.invFun (eα a))).stk h.tm.k₁).length ≤
      (eα a).length := by
    have h1 := initList_stk_length_le h.tm (𝒳        h.inputAlphabet.invFun (eα a)) h.tm.k₁
    simpa using h1
  rw [hhalt] at hlen
  have hsteps : hout.steps ≤ h.time.eval (eα a).length := hout.steps_le_m
  have hmul : hout.steps * maxPushes h.tm ≤ h.time.eval (eα a).length * maxPushes h.tm :=
    𝓦                    _ hsteps
  simp only [outputPoly, 𝓀                  , 𝓉                , 𝓇                  ,
    𝓈                ]
  omega

end OutputLengthBound

section SubroutineEmbedding

variable {K_H Λ_H σ_H : Type} {Γ_H : K_H → Type}

private def mkStk {M : FinTM2} (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k)) :
    ∀ k : K_H ⊕ M.K, List (Sum.elim Γ_H M.Γ k)
  | .inl k => S_H k
  | .inr k => S_M k

private lemma update_mkStk_inr [DecidableEq K_H] {M : FinTM2}
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k))
    (k : M.K) (l : List (M.Γ k)) :
    𝒦               (mkStk S_H S_M) (Sum.inr k) l =
      mkStk S_H (𝒦               S_M k l) := by
  funext x
  cases x with
  | inl k' => simp [mkStk, 𝒦              ]
  | inr k' =>
      by_cases h : k' = k
      · subst h; simp [mkStk, 𝒦              ]
      · simp [mkStk, 𝒦              , h]

private lemma update_mkStk_inl [DecidableEq K_H] {M : FinTM2}
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k))
    (k : K_H) (l : List (Γ_H k)) :
    𝒦               (mkStk S_H S_M) (Sum.inl k) l =
      mkStk (𝒦               S_H k l) S_M := by
  funext x
  cases x with
  | inl k' =>
      by_cases h : k' = k
      · subst h; simp [mkStk, 𝒦              ]
      · simp [mkStk, 𝒦              , h]
  | inr k' => simp [mkStk, 𝒦              ]

private def embedStmt {M : FinTM2} (retLabel : σ_H → Λ_H) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ)
  | .push k f q => .push (.inr k) (fun s => f s.2) (embedStmt retLabel q)
  | .peek k f q => .peek (.inr k) (fun s o => (s.1, f s.2 o)) (embedStmt retLabel q)
  | .pop k f q => .pop (.inr k) (fun s o => (s.1, f s.2 o)) (embedStmt retLabel q)
  | .load f q => .load (fun s => (s.1, f s.2)) (embedStmt retLabel q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2) (embedStmt retLabel q₁) (embedStmt retLabel q₂)
  | .goto f => .goto (fun s => .inr (f s.2))
  | .halt => .goto (fun s => .inl (retLabel s.1))

private lemma stepAux_embedStmt [DecidableEq K_H] {M : FinTM2} (retLabel : σ_H → Λ_H)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v_H : σ_H) (v_M : M.σ)
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k)) :
    let r := TM2.stepAux q v_M S_M
    TM2.stepAux (embedStmt (Γ_H := Γ_H) retLabel q) (v_H, v_M) (mkStk S_H S_M) =
      ⟨some (r.l.elim (Sum.inl (retLabel v_H)) Sum.inr), (v_H, r.var), mkStk S_H r.stk⟩ := by
  induction q generalizing v_M S_M with
  | push k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      erw [update_mkStk_inr]
      exact ih v_M (𝒦               S_M k (f v_M :: S_M k))
  | peek k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      exact ih (f v_M (S_M k).head?) S_M
  | pop k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      erw [update_mkStk_inr]
      exact ih (f v_M (S_M k).head?) (𝒦               S_M k (S_M k).tail)
  | load f q ih =>
      simp only [embedStmt, TM2.stepAux]
      exact ih (f v_M) S_M
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedStmt, TM2.stepAux]
      cases f v_M
      · exact ih₂ v_M S_M
      · exact ih₁ v_M S_M
  | goto f => simp [embedStmt, TM2.stepAux]
  | halt => simp [embedStmt, TM2.stepAux]

private lemma iterate_step_embed [DecidableEq K_H] {M : FinTM2}
    (retLabel : σ_H → Λ_H)
    (m_host : Λ_H ⊕ M.Λ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ))
    (hm : ∀ l : M.Λ, m_host (.inr l) = embedStmt (Γ_H := Γ_H) retLabel (M.m l))
    (v_H : σ_H) (S_H : ∀ k : K_H, List (Γ_H k)) :
    ∀ (steps : ℕ) (l : M.Λ) (v_M v_M' : M.σ) (S_M S_M' : ∀ k : M.K, List (M.Γ k)),
      (flip bind M.step)^[steps] (some ⟨some l, v_M, S_M⟩) = some ⟨none, v_M', S_M'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩) =
        some ⟨some (.inl (retLabel v_H)), (v_H, v_M'), mkStk S_H S_M'⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro l v_M v_M' S_M S_M' h
      simp only [𝒿                          ] at h; cases h
  | succ steps ih =>
      intro l v_M v_M' S_M S_M' h
      rw [𝓅                          ] at h ⊢
      change (flip bind M.step)^[steps] (M.step ⟨some l, v_M, S_M⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩) = _
      have hMstep : M.step ⟨some l, v_M, S_M⟩ = some (TM2.stepAux (M.m l) v_M S_M) := rfl
      have hHstep : TM2.step m_host ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩ =
          some (TM2.stepAux (embedStmt (Γ_H := Γ_H) retLabel (M.m l)) (v_H, v_M) (mkStk S_H S_M)) := by
        simp [TM2.step, hm]
      rw [hMstep] at h
      rw [hHstep, stepAux_embedStmt (Γ_H := Γ_H) retLabel (M.m l) v_H v_M S_H S_M]
      rcases hr : TM2.stepAux (M.m l) v_M S_M with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [𝒿                          , 𝓋                ] at h ⊢
              rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M.step)^[steps'] (M.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h; nomatch h
      | some l' => exact ih l' rv v_M' rs S_M' h

end SubroutineEmbedding

section Composition

private inductive CompStack (K₁ K₂ : Type)
  | scratch : CompStack K₁ K₂
  | left : K₁ → CompStack K₁ K₂
  | right : K₂ → CompStack K₁ K₂
  deriving DecidableEq

private inductive CompLabel (Λ₁ Λ₂ : Type)
  | rev1 : CompLabel Λ₁ Λ₂
  | rev2 : CompLabel Λ₁ Λ₂
  | done : CompLabel Λ₁ Λ₂
  | left : Λ₁ → CompLabel Λ₁ Λ₂
  | right : Λ₂ → CompLabel Λ₁ Λ₂

private def CompΓ (M₁ M₂ : FinTM2) : CompStack M₁.K M₂.K → Type
  | .scratch => Bool
  | .left k₁ => M₁.Γ k₁
  | .right k₂ => M₂.Γ k₂

private def embedLeft {M₁ M₂ : FinTM2} :
    TM2.Stmt M₁.Γ M₁.Λ M₁.σ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ)
  | .push k f q => .push (.left k) (fun s => f s.2.1) (embedLeft q)
  | .peek k f q => .peek (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .pop k f q => .pop (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (embedLeft q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (embedLeft q₁) (embedLeft q₂)
  | .goto f => .goto (fun s => .left (f s.2.1))
  | .halt => .goto (fun _ => .rev1)

private def embedRight {M₁ M₂ : FinTM2} :
    TM2.Stmt M₂.Γ M₂.Λ M₂.σ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ)
  | .push k f q => .push (.right k) (fun s => f s.2.2) (embedRight q)
  | .peek k f q => .peek (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .pop k f q => .pop (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .load f q => .load (fun s => (s.1, s.2.1, f s.2.2)) (embedRight q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.2) (embedRight q₁) (embedRight q₂)
  | .goto f => .goto (fun s => .right (f s.2.2))
  | .halt => .goto (fun _ => .done)

private def mkCompStk {M₁ M₂ : FinTM2}
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ k : CompStack M₁.K M₂.K, List (CompΓ M₁ M₂ k)
  | .scratch => scr
  | .left k₁ => S₁ k₁
  | .right k₂ => S₂ k₂

private lemma update_mkCompStk_left {M₁ M₂ : FinTM2}
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₁.K) (l : List (M₁.Γ k)) :
    𝒦               (mkCompStk scr S₁ S₂) (.left k) l =
      mkCompStk scr (𝒦               S₁ k l) S₂ := by
  funext x
  cases x with
  | scratch => simp [mkCompStk, 𝒦              ]; rfl
  | left k' =>
      by_cases h : k' = k
      · subst h; simp [mkCompStk, 𝒦              ]; rfl
      · simp [mkCompStk, 𝒦              , h]; rfl
  | right k' => simp [mkCompStk, 𝒦              ]; rfl

private lemma update_mkCompStk_right {M₁ M₂ : FinTM2}
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₂.K) (l : List (M₂.Γ k)) :
    𝒦               (mkCompStk scr S₁ S₂) (.right k) l =
      mkCompStk scr S₁ (𝒦               S₂ k l) := by
  funext x
  cases x with
  | scratch => simp [mkCompStk, 𝒦              ]; rfl
  | left k' => simp [mkCompStk, 𝒦              ]; rfl
  | right k' =>
      by_cases h : k' = k
      · subst h; simp [mkCompStk, 𝒦              ]; rfl
      · simp [mkCompStk, 𝒦              , h]; rfl

private lemma update_mkCompStk_scratch {M₁ M₂ : FinTM2}
    (scr scr' : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    𝒦               (mkCompStk scr S₁ S₂) .scratch scr' = mkCompStk scr' S₁ S₂ := by
  funext x
  cases x <;> (simp [mkCompStk, 𝒦              ]; rfl)

private lemma stepAux_embedLeft {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (vo : Option Bool) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₁ S₁
    TM2.stepAux (embedLeft (M₂ := M₂) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
      ⟨some (r.l.elim .rev1 .left), (vo, r.var, v₂), mkCompStk scr r.stk S₂⟩ := by
  induction q generalizing v₁ S₁ with
  | push k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]
      erw [update_mkCompStk_left]
      exact ih v₁ (𝒦               S₁ k (f v₁ :: S₁ k))
  | peek k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]
      exact ih (f v₁ (S₁ k).head?) S₁
  | pop k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]
      erw [update_mkCompStk_left]
      exact ih (f v₁ (S₁ k).head?) (𝒦               S₁ k (S₁ k).tail)
  | load f q ih =>
      simp only [embedLeft, TM2.stepAux]
      exact ih (f v₁) S₁
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedLeft, TM2.stepAux]
      cases f v₁
      · exact ih₂ v₁ S₁
      · exact ih₁ v₁ S₁
  | goto f => simp [embedLeft, TM2.stepAux]
  | halt => simp [embedLeft, TM2.stepAux]

private lemma stepAux_embedRight {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (vo : Option Bool) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₂ S₂
    TM2.stepAux (embedRight (M₁ := M₁) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
      ⟨some (r.l.elim .done .right), (vo, v₁, r.var), mkCompStk scr S₁ r.stk⟩ := by
  induction q generalizing v₂ S₂ with
  | push k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]
      erw [update_mkCompStk_right]
      exact ih v₂ (𝒦               S₂ k (f v₂ :: S₂ k))
  | peek k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]
      exact ih (f v₂ (S₂ k).head?) S₂
  | pop k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]
      erw [update_mkCompStk_right]
      exact ih (f v₂ (S₂ k).head?) (𝒦               S₂ k (S₂ k).tail)
  | load f q ih =>
      simp only [embedRight, TM2.stepAux]
      exact ih (f v₂) S₂
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedRight, TM2.stepAux]
      cases f v₂
      · exact ih₂ v₂ S₂
      · exact ih₁ v₂ S₂
  | goto f => simp [embedRight, TM2.stepAux]
  | halt => simp [embedRight, TM2.stepAux]

private lemma iterate_step_embedLeft {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ))
    (hm : ∀ l : M₁.Λ, m_host (.left l) = embedLeft (M₂ := M₂) (M₁.m l)) :
    ∀ (steps : ℕ) (l : M₁.Λ) (v₁ v₁' : M₁.σ) (S₁ S₁' : ∀ k, List (M₁.Γ k)),
      (flip bind M₁.step)^[steps] (some ⟨some l, v₁, S₁⟩) = some ⟨none, v₁', S₁'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.left l), (none, v₁, M₂.initialState),
            mkCompStk [] S₁ (fun _ => [])⟩) =
        some ⟨some .rev1, (none, v₁', M₂.initialState),
          mkCompStk [] S₁' (fun _ => [])⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro l v₁ v₁' S₁ S₁' h; simp only [𝒿                          ] at h; cases h
  | succ steps ih =>
      intro l v₁ v₁' S₁ S₁' h
      rw [𝓅                          ] at h ⊢
      change (flip bind M₁.step)^[steps] (M₁.step ⟨some l, v₁, S₁⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState),
          mkCompStk [] S₁ (fun _ => [])⟩) = _
      have hMstep : M₁.step ⟨some l, v₁, S₁⟩ = some (TM2.stepAux (M₁.m l) v₁ S₁) := rfl
      have hHstep : TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState),
          mkCompStk [] S₁ (fun _ => [])⟩ =
          some (TM2.stepAux (embedLeft (M₂ := M₂) (M₁.m l))
            (none, v₁, M₂.initialState) (mkCompStk [] S₁ (fun _ => []))) := by
        simp [TM2.step, hm]
      rw [hMstep] at h
      rw [hHstep, stepAux_embedLeft]
      rcases hr : TM2.stepAux (M₁.m l) v₁ S₁ with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero => simp only [𝒿                          , 𝓋                ] at h ⊢; rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M₁.step)^[steps'] (M₁.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₁.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h; nomatch h
      | some l' => exact ih l' rv v₁' rs S₁' h

private lemma iterate_step_embedRight {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ))
    (hm : ∀ l : M₂.Λ, m_host (.right l) = embedRight (M₁ := M₁) (M₂.m l)) :
    ∀ (steps : ℕ) (l : M₂.Λ) (v₂ v₂' : M₂.σ) (S₂ S₂' : ∀ k, List (M₂.Γ k)),
      (flip bind M₂.step)^[steps] (some ⟨some l, v₂, S₂⟩) = some ⟨none, v₂', S₂'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.right l), (none, M₁.initialState, v₂),
            mkCompStk [] (fun _ => []) S₂⟩) =
        some ⟨some .done, (none, M₁.initialState, v₂'),
          mkCompStk [] (fun _ => []) S₂'⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro l v₂ v₂' S₂ S₂' h; simp only [𝒿                          ] at h; cases h
  | succ steps ih =>
      intro l v₂ v₂' S₂ S₂' h
      rw [𝓅                          ] at h ⊢
      change (flip bind M₂.step)^[steps] (M₂.step ⟨some l, v₂, S₂⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
          mkCompStk [] (fun _ => []) S₂⟩) = _
      have hMstep : M₂.step ⟨some l, v₂, S₂⟩ = some (TM2.stepAux (M₂.m l) v₂ S₂) := rfl
      have hHstep : TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
          mkCompStk [] (fun _ => []) S₂⟩ =
          some (TM2.stepAux (embedRight (M₁ := M₁) (M₂.m l))
            (none, M₁.initialState, v₂) (mkCompStk [] (fun _ => []) S₂)) := by
        simp [TM2.step, hm]
      rw [hMstep] at h
      rw [hHstep, stepAux_embedRight]
      rcases hr : TM2.stepAux (M₂.m l) v₂ S₂ with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero => simp only [𝒿                          , 𝓋                ] at h ⊢; rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M₂.step)^[steps'] (M₂.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₂.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h; nomatch h
      | some l' => exact ih l' rv v₂' rs S₂' h

private theorem tm2_comp
    {α β γ : Type} {eα : α → List Bool} {eβ : β → List Bool} {eγ : γ → List Bool}
    {f : α → β} {g : β → γ}
    (h1 : TM2ComputableInPolyTime eα eβ f)
    (h2 : TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (TM2ComputableInPolyTime eα eγ (g ∘ f)) := by
  let M₁ := h1.tm
  let M₂ := h2.tm
  have : Fintype M₁.K := M₁.kFin
  have : Fintype M₂.K := M₂.kFin
  have : Fintype M₁.Λ := M₁.ΛFin
  have : Fintype M₂.Λ := M₂.ΛFin
  have : Fintype M₁.σ := M₁.σFin
  have : Fintype M₂.σ := M₂.σFin
  have : Fintype (CompStack M₁.K M₂.K) :=
    𝓩               (Unit ⊕ (M₁.K ⊕ M₂.K))
      { toFun := fun
          | .inl () => .scratch
          | .inr (.inl k) => .left k
          | .inr (.inr k) => .right k
        invFun := fun
          | .scratch => .inl ()
          | .left k => .inr (.inl k)
          | .right k => .inr (.inr k)
        left_inv := fun x => by rcases x with ⟨⟩ | (k | k) <;> rfl
        right_inv := fun x => by cases x <;> rfl }
  have : Fintype (CompLabel M₁.Λ M₂.Λ) :=
    𝓩               (Fin 3 ⊕ (M₁.Λ ⊕ M₂.Λ))
      { toFun := fun
          | .inl 0 => .rev1
          | .inl 1 => .rev2
          | .inl 2 => .done
          | .inr (.inl l) => .left l
          | .inr (.inr l) => .right l
        invFun := fun
          | .rev1 => .inl 0
          | .rev2 => .inl 1
          | .done => .inl 2
          | .left l => .inr (.inl l)
          | .right l => .inr (.inr l)
        left_inv := fun x => by
          rcases x with i | (l | l)
          · fin_cases i <;> rfl
          · rfl
          · rfl
        right_inv := fun x => by cases x <;> rfl }
  let tm : FinTM2 :=
    { K := CompStack M₁.K M₂.K
      k₀ := .left M₁.k₀
      k₁ := .right M₂.k₁
      Γ := CompΓ M₁ M₂
      Λ := CompLabel M₁.Λ M₂.Λ
      main := .left M₁.main
      σ := Option Bool × M₁.σ × M₂.σ
      initialState := (none, M₁.initialState, M₂.initialState)
      Γk₀Fin := M₁.Γk₀Fin
      m := fun l => match l with
        | .left l₁ => embedLeft (M₂ := M₂) (M₁.m l₁)
        | .right l₂ => embedRight (M₁ := M₁) (M₂.m l₂)
        | .rev1 =>
            .pop (.left M₁.k₁) (fun s o => (o.map h1.outputAlphabet, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push .scratch (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev1)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
        | .rev2 =>
            .pop .scratch (fun s o => (o, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push (.right M₂.k₀) (fun s => h2.inputAlphabet.invFun (s.1.getD false))
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .right M₂.main)))
        | .done => .halt }
  have hrev1 : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
          mkCompStk acc (haltList M₁ (xs.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
        (some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
          mkCompStk (xs.reverse ++ acc) (fun _ => []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩ =
            some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (fun _ => []) (fun _ => [])⟩ := by
          have hhd : (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk M₁.k₁ = [] := by
            simp [haltList]
          change some (TM2.stepAux (tm.m .rev1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          rw [hhd]
          simp only [𝒪             , 𝓪              , 𝒩                 , cond_false, 𝒬            ]
          congr 1; congr 1
          erw [update_mkCompStk_left]
          congr 1; funext k
          by_cases hk : k = M₁.k₁
          · subst hk; simp
          · simp [haltList, hk]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (haltList M₁ ((x :: xs).map h1.outputAlphabet.invFun)).stk
                (fun _ => [])⟩ =
            some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk (x :: acc) (haltList M₁ (xs.map h1.outputAlphabet.invFun)).stk
                (fun _ => [])⟩ := by
          have hhd : (haltList M₁ ((x :: xs).map h1.outputAlphabet.invFun)).stk M₁.k₁ =
              h1.outputAlphabet.invFun x :: xs.map h1.outputAlphabet.invFun := by
            simp [haltList]
          change some (TM2.stepAux (tm.m .rev1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          rw [hhd]
          simp only [𝒞              , 𝓍              , 𝒥                 ,
            cond_true, 𝒱               , 𝒢             ]
          congr 1; congr 1
          erw [update_mkCompStk_left, update_mkCompStk_scratch]
          dsimp only [mkCompStk]
          congr 1
          · exact congrArg (· :: acc) (h1.outputAlphabet.right_inv x)
          · funext k
            by_cases hk : k = M₁.k₁
            · subst hk; simp [haltList]
            · simp [haltList, hk]
        have hrest := ih (x :: acc)
        have hrev_eq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev_eq] at hrest
        exact evalsToInTime_step hstep hrest
  have hrev2 : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
          mkCompStk xs (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
          mkCompStk [] (fun _ => [])
            (initList M₂ ((xs.reverse ++ acc).map h2.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .rev2) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          simp only [𝒪             , 𝒩                 , cond_false, 𝒬            ]
          congr 1; congr 1
          erw [update_mkCompStk_scratch]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk (x :: xs) (fun _ => [])
                (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
            some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk xs (fun _ => [])
                (initList M₂ ((x :: acc).map h2.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .rev2) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          simp only [𝒞              , 𝒥                 , cond_true, 𝒱               ,
            𝒢             ]
          congr 1; congr 1
          erw [update_mkCompStk_scratch, update_mkCompStk_right]
          dsimp only [mkCompStk]
          congr 1; funext k
          by_cases hk : k = M₂.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih (x :: acc)
        have hrev_eq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev_eq] at hrest
        exact evalsToInTime_step hstep hrest
  let T : Polynomial ℕ :=
    h1.time + 𝒯            2 * outputPoly h1 + 𝒯            3 + h2.time.comp (outputPoly h1)
  refine ⟨{
    tm := tm
    inputAlphabet := h1.inputAlphabet
    outputAlphabet := h2.outputAlphabet
    time := T
    outputsFun := fun a => by
      let n := (eα a).length
      let y := eβ (f a)
      have hinit_eq : initList tm (𝒳        h1.inputAlphabet.invFun (eα a)) =
          ⟨some (.left M₁.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (initList M₁ (𝒳        h1.inputAlphabet.invFun (eα a))).stk
              (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ =>
            by_cases hk : k₁ = M₁.k₀
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
        | right k₂ => simp [tm, mkCompStk]; rfl
      have hhalt_eq : haltList tm (𝒳        h2.outputAlphabet.invFun (eγ (g (f a)))) =
          ⟨none, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (𝒳        h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ => simp [tm, mkCompStk]; rfl
        | right k₂ =>
            by_cases hk : k₂ = M₂.k₁
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
      have hp1_raw := h1.outputsFun a
      have hp1 : EvalsToInTime tm.step
          (initList tm (𝒳        h1.inputAlphabet.invFun (eα a)))
          (some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (haltList M₁ (y.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩)
          (h1.time.eval n) := by
        rw [hinit_eq]
        exact ⟨⟨hp1_raw.steps, iterate_step_embedLeft tm.m (fun _ => rfl) hp1_raw.steps
          M₁.main M₁.initialState M₁.initialState _ _ hp1_raw.evals_in_steps⟩, hp1_raw.steps_le_m⟩
      have hp2 : EvalsToInTime tm.step
          ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (haltList M₁ (y.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
          (some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk y.reverse (fun _ => []) (fun _ => [])⟩)
          (y.length + 1) := by
        simpa using hrev1 y []
      have hp3 : EvalsToInTime tm.step
          ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk y.reverse (fun _ => []) (fun _ => [])⟩
          (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (y.map h2.inputAlphabet.invFun)).stk⟩)
          (y.length + 1) := by
        have hinit_nil : (initList M₂ ([].map h2.inputAlphabet.invFun)).stk = fun _ => [] := by
          funext k; unfold initList; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have h := hrev2 y.reverse []
        rw [hinit_nil, 𝒾                   , 𝒵              , 𝒽                  ] at h
        exact h
      have hp4_raw := h2.outputsFun (f a)
      have hp4 : EvalsToInTime tm.step
          ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (y.map h2.inputAlphabet.invFun)).stk⟩
          (some ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (𝒳        h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩)
          (h2.time.eval y.length) :=
        ⟨⟨hp4_raw.steps, iterate_step_embedRight tm.m (fun _ => rfl) hp4_raw.steps
          M₂.main M₂.initialState M₂.initialState _ _ hp4_raw.evals_in_steps⟩, hp4_raw.steps_le_m⟩
      have hp5 : EvalsToInTime tm.step
          ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (𝒳        h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩
          (some (haltList tm (𝒳        h2.outputAlphabet.invFun (eγ (g (f a))))))
          1 := by
        rw [hhalt_eq]
        exact evalsToInTime_step rfl (EvalsToInTime.refl _ _)
      have hchain := ((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
        _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5)
      have hylen : y.length ≤ (outputPoly h1).eval n := output_length_le_outputPoly h1 a
      have hh2_mono : h2.time.eval y.length ≤ (h2.time.comp (outputPoly h1)).eval n := by
        rw [𝓹                   ]
        exact poly_eval_mono h2.time hylen
      have hbound : 1 + (h2.time.eval y.length + ((y.length + 1) + ((y.length + 1) +
          h1.time.eval n))) ≤ T.eval n := by
        simp only [T, 𝓀                  , 𝓇                  , 𝓈                ]
        omega
      exact evalsToInTime_mono hchain hbound }⟩

private theorem tm2_comp_nonempty
    {α β γ : Type} {eα : α → List Bool} {eβ : β → List Bool} {eγ : γ → List Bool}
    {f : α → β} {g : β → γ}
    (hf : Nonempty (TM2ComputableInPolyTime eα eβ f))
    (hg : Nonempty (TM2ComputableInPolyTime eβ eγ g)) :
    Nonempty (TM2ComputableInPolyTime eα eγ (g ∘ f)) := by
  obtain ⟨m1⟩ := hf
  obtain ⟨m2⟩ := hg
  exact tm2_comp m1 m2

end Composition

section MapSecond

private def mkH3 (s0 s1 s2 : List Bool) : ∀ _ : Fin 3, List Bool
  | 0 => s0
  | 1 => s1
  | 2 => s2

private lemma update_mkH3_0 (s0 s0' s1 s2 : List Bool) :
    𝒦               (mkH3 s0 s1 s2) 0 s0' = mkH3 s0' s1 s2 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH3_1 (s0 s1 s1' s2 : List Bool) :
    𝒦               (mkH3 s0 s1 s2) 1 s1' = mkH3 s0 s1' s2 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH3_2 (s0 s1 s2 s2' : List Bool) :
    𝒦               (mkH3 s0 s1 s2) 2 s2' = mkH3 s0 s1 s2' := by
  funext k; fin_cases k <;> rfl

private theorem tm2_mapSnd
    {α β γ : Type} {eα : α → List Bool} {eβ : β → List Bool} {eγ : γ → List Bool}
    {g : β → γ} (hg : TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (TM2ComputableInPolyTime (pairEnc eα eβ) (pairEnc eα eγ) (fun p => (p.1, g p.2))) := by
  let M := hg.tm
  have : Fintype M.K := M.kFin
  have : Fintype M.Λ := M.ΛFin
  have : Fintype M.σ := M.σFin
  let tm : FinTM2 :=
    { K := Fin 3 ⊕ M.K
      k₀ := .inl 0
      k₁ := .inl 0
      Γ := Sum.elim (fun _ : Fin 3 => Bool) M.Γ
      Λ := Fin 6 ⊕ M.Λ
      main := .inl 0
      σ := Option Bool × M.σ
      initialState := (none, M.initialState)
      Γk₀Fin := (inferInstance : Fintype Bool)
      m := fun
        | .inr l => embedStmt (Γ_H := fun _ : Fin 3 => Bool) (fun _ => (3 : Fin 6)) (M.m l)
        | .inl 0 =>
            .pop (.inl 0) (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.push (.inl 1) (fun _ => true)
                  (.pop (.inl 0) (fun s o => (o, s.2))
                    (.push (.inl 1) (fun s => s.1.getD false)
                      (.load (fun s => (none, s.2)) (.goto fun _ => .inl 0)))))
                (.push (.inl 1) (fun _ => false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 1))))
        | .inl 1 =>
            .pop (.inl 0) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 2) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 1)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 2)))
        | .inl 2 =>
            .pop (.inl 2) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inr M.k₀) (fun s => hg.inputAlphabet.invFun (s.1.getD false))
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 2)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inr M.main)))
        | .inl 3 =>
            .pop (.inr M.k₁) (fun s o => (o.map hg.outputAlphabet, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 2) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 3)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 4)))
        | .inl 4 =>
            .pop (.inl 2) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 0) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 4)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 5)))
        | .inl 5 =>
            .pop (.inl 1) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 0) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 5)))
                (.load (fun s => (none, s.2)) .halt)) }
  have hsave : ∀ (u rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 0), (none, M.initialState), mkStk (mkH3 (delimit u ++ rest) acc []) (fun _ => [])⟩
        (some ⟨some (.inl 1), (none, M.initialState),
          mkStk (mkH3 rest ((delimit u).reverse ++ acc) []) (fun _ => [])⟩)
        (u.length + 1) := by
    intro u
    induction u with
    | nil =>
        intro rest acc
        have hstep : tm.step
            ⟨some (.inl 0), (none, M.initialState),
              mkStk (mkH3 (delimit [] ++ rest) acc []) (fun _ => [])⟩ =
            some ⟨some (.inl 1), (none, M.initialState),
              mkStk (mkH3 rest (false :: acc) []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 0)) _ _) = _
          dsimp only [tm, TM2.stepAux, delimit, 𝒴               , 𝒰              , mkStk, mkH3, Sum.elim]
          simp only [𝒞              , 𝒢             , show (some false == some true) = false from rfl,
            cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_0, update_mkStk_inl, update_mkH3_1]
          rfl
        simp only [delimit, 𝓔                , 𝒷               , 𝒰              , 𝒴               ,
          𝒻              ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b u ih =>
        intro rest acc
        have hstep : tm.step
            ⟨some (.inl 0), (none, M.initialState),
              mkStk (mkH3 (delimit (b :: u) ++ rest) acc []) (fun _ => [])⟩ =
            some ⟨some (.inl 0), (none, M.initialState),
              mkStk (mkH3 (delimit u ++ rest) (b :: true :: acc) []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 0)) _ _) = _
          dsimp only [tm, TM2.stepAux, delimit, 𝒴               , mkStk, mkH3, Sum.elim]
          simp only [𝒞              , 𝒢             , beq_self_eq_true, cond_true]
          erw [update_mkStk_inl, update_mkH3_0, update_mkStk_inl, update_mkH3_1]
          dsimp only [mkStk, mkH3, Sum.elim]
          simp only [𝒞              , 𝒢             , 𝒱               ]
          erw [update_mkStk_inl, update_mkH3_0, update_mkStk_inl, update_mkH3_1]
          rfl
        have hrest := ih rest (b :: true :: acc)
        have hrev : (delimit u).reverse ++ b :: true :: acc = (delimit (b :: u)).reverse ++ acc := by
          simp [delimit]
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hrevToScr : ∀ (xs s1 acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 1), (none, M.initialState), mkStk (mkH3 xs s1 acc) (fun _ => [])⟩
        (some ⟨some (.inl 2), (none, M.initialState), mkStk (mkH3 [] s1 (xs.reverse ++ acc)) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro s1 acc
        have hstep : tm.step
            ⟨some (.inl 1), (none, M.initialState), mkStk (mkH3 [] s1 acc) (fun _ => [])⟩ =
            some ⟨some (.inl 2), (none, M.initialState), mkStk (mkH3 [] s1 acc) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 1)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          simp only [𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_0]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro s1 acc
        have hstep : tm.step
            ⟨some (.inl 1), (none, M.initialState), mkStk (mkH3 (x :: xs) s1 acc) (fun _ => [])⟩ =
            some ⟨some (.inl 1), (none, M.initialState), mkStk (mkH3 xs s1 (x :: acc)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 1)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          simp only [𝒞              , 𝒢             , 𝒥                 , cond_true, 𝒱               ]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_0, update_mkStk_inl, update_mkH3_2]
          rfl
        have hrest := ih s1 (x :: acc)
        have hrev : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hloadM : ∀ (xs s1 acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 2), (none, M.initialState),
          mkStk (mkH3 [] s1 xs) (initList M (acc.map hg.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.inr M.main), (none, M.initialState),
          mkStk (mkH3 [] s1 []) (initList M ((xs.reverse ++ acc).map hg.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro s1 acc
        have hstep : tm.step
            ⟨some (.inl 2), (none, M.initialState),
              mkStk (mkH3 [] s1 []) (initList M (acc.map hg.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inr M.main), (none, M.initialState),
              mkStk (mkH3 [] s1 []) (initList M (acc.map hg.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl 2)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          simp only [𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_2]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro s1 acc
        have hstep : tm.step
            ⟨some (.inl 2), (none, M.initialState),
              mkStk (mkH3 [] s1 (x :: xs)) (initList M (acc.map hg.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl 2), (none, M.initialState),
              mkStk (mkH3 [] s1 xs) (initList M ((x :: acc).map hg.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl 2)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          simp only [𝒞              , 𝒢             , 𝒥                 , cond_true, 𝒱               ]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_2, update_mkStk_inr]
          dsimp only [mkStk]
          congr 1; funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih s1 (x :: acc)
        have hrev : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hunloadM : ∀ (xs s1 acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 3), (none, M.initialState),
          mkStk (mkH3 [] s1 acc) (haltList M (xs.map hg.outputAlphabet.invFun)).stk⟩
        (some ⟨some (.inl 4), (none, M.initialState),
          mkStk (mkH3 [] s1 (xs.reverse ++ acc)) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro s1 acc
        have hstep : tm.step
            ⟨some (.inl 3), (none, M.initialState),
              mkStk (mkH3 [] s1 acc) (haltList M ([].map hg.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl 4), (none, M.initialState),
              mkStk (mkH3 [] s1 acc) (fun _ => [])⟩ := by
          have hhd : (haltList M ([].map hg.outputAlphabet.invFun)).stk M.k₁ = [] := by
            simp [haltList]
          change some (TM2.stepAux (tm.m (.inl 3)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          rw [hhd]
          simp only [𝒪             , 𝒬            , 𝓪              , 𝒩                 , cond_false]
          congr 1; congr 1
          erw [update_mkStk_inr]
          congr 1; funext k
          by_cases hk : k = M.k₁
          · subst hk; simp
          · simp [haltList, hk]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro s1 acc
        have hstep : tm.step
            ⟨some (.inl 3), (none, M.initialState),
              mkStk (mkH3 [] s1 acc) (haltList M ((x :: xs).map hg.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl 3), (none, M.initialState),
              mkStk (mkH3 [] s1 (x :: acc)) (haltList M (xs.map hg.outputAlphabet.invFun)).stk⟩ := by
          have hhd : (haltList M ((x :: xs).map hg.outputAlphabet.invFun)).stk M.k₁ =
              hg.outputAlphabet.invFun x :: xs.map hg.outputAlphabet.invFun := by
            simp [haltList]
          change some (TM2.stepAux (tm.m (.inl 3)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          rw [hhd]
          simp only [𝒞              , 𝒢             , 𝓍              , 𝒥                 ,
            cond_true, 𝒱               ]
          congr 1; congr 1
          erw [update_mkStk_inr, update_mkStk_inl, update_mkH3_2]
          congr 1
          · congr 1; exact congrArg (· :: acc) (hg.outputAlphabet.right_inv x)
          · funext k
            by_cases hk : k = M.k₁
            · subst hk; simp [haltList]
            · simp [haltList, hk]
        have hrest := ih s1 (x :: acc)
        have hrev : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hrevOut : ∀ (xs s1 acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 4), (none, M.initialState), mkStk (mkH3 acc s1 xs) (fun _ => [])⟩
        (some ⟨some (.inl 5), (none, M.initialState), mkStk (mkH3 (xs.reverse ++ acc) s1 []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro s1 acc
        have hstep : tm.step
            ⟨some (.inl 4), (none, M.initialState), mkStk (mkH3 acc s1 []) (fun _ => [])⟩ =
            some ⟨some (.inl 5), (none, M.initialState), mkStk (mkH3 acc s1 []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 4)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          simp only [𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_2]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro s1 acc
        have hstep : tm.step
            ⟨some (.inl 4), (none, M.initialState), mkStk (mkH3 acc s1 (x :: xs)) (fun _ => [])⟩ =
            some ⟨some (.inl 4), (none, M.initialState), mkStk (mkH3 (x :: acc) s1 xs) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 4)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          simp only [𝒞              , 𝒢             , 𝒥                 , cond_true, 𝒱               ]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_2, update_mkStk_inl, update_mkH3_0]
          rfl
        have hrest := ih s1 (x :: acc)
        have hrev : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hrestore : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 5), (none, M.initialState), mkStk (mkH3 acc xs []) (fun _ => [])⟩
        (some ⟨none, (none, M.initialState), mkStk (mkH3 (xs.reverse ++ acc) [] []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some (.inl 5), (none, M.initialState), mkStk (mkH3 acc [] []) (fun _ => [])⟩ =
            some ⟨none, (none, M.initialState), mkStk (mkH3 acc [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 5)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          simp only [𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_1]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some (.inl 5), (none, M.initialState), mkStk (mkH3 acc (x :: xs) []) (fun _ => [])⟩ =
            some ⟨some (.inl 5), (none, M.initialState), mkStk (mkH3 (x :: acc) xs []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 5)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          simp only [𝒞              , 𝒢             , 𝒥                 , cond_true, 𝒱               ]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_1, update_mkStk_inl, update_mkH3_0]
          rfl
        have hrest := ih (x :: acc)
        have hrev : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  let T : Polynomial ℕ :=
    𝒯            4 * 𝒸            + 𝒯            6 + hg.time + 𝒯            2 * outputPoly hg
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun p => by
      rcases p with ⟨a, b⟩
      let u := eα a
      let v := eβ b
      let y := eγ (g b)
      have hinit : initList tm (𝒳        (Equiv.refl Bool).invFun (pairEnc eα eβ (a, b))) =
          ⟨some (.inl 0), (none, M.initialState),
            mkStk (mkH3 (delimit u ++ v) [] []) (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | inl i => fin_cases i <;> (simp [tm, mkStk, mkH3, pairEnc, u, v]; try rfl)
        | inr j => rfl
      have hhalt : haltList tm (𝒳        (Equiv.refl Bool).invFun (pairEnc eα eγ (a, g b))) =
          ⟨none, (none, M.initialState),
            mkStk (mkH3 (delimit u ++ y) [] []) (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | inl i => fin_cases i <;> (simp [tm, mkStk, mkH3, pairEnc, u, y]; try rfl)
        | inr j => rfl
      have hinit_nil : (initList M ([].map hg.inputAlphabet.invFun)).stk = fun _ => [] := by
        funext k; unfold initList; dsimp only; split_ifs with hk
        · cases hk; rfl
        · rfl
      have hp1 := hsave u v []
      rw [𝒵              ] at hp1
      have hp2 := hrevToScr v (delimit u).reverse []
      rw [𝒵              ] at hp2
      have hp3 := hloadM v.reverse (delimit u).reverse []
      rw [hinit_nil, 𝒾                   , 𝒵              , 𝒽                  ] at hp3
      have hp4_raw := hg.outputsFun b
      have hp4 : EvalsToInTime tm.step
          ⟨some (.inr M.main), (none, M.initialState),
            mkStk (mkH3 [] (delimit u).reverse [])
              (initList M (v.map hg.inputAlphabet.invFun)).stk⟩
          (some ⟨some (.inl 3), (none, M.initialState),
            mkStk (mkH3 [] (delimit u).reverse [])
              (haltList M (y.map hg.outputAlphabet.invFun)).stk⟩)
          (hg.time.eval v.length) :=
        ⟨⟨hp4_raw.steps, iterate_step_embed (Γ_H := fun _ : Fin 3 => Bool)
          (fun _ => (3 : Fin 6)) tm.m (fun _ => rfl) (none, M.initialState).1
          (mkH3 [] (delimit u).reverse []) hp4_raw.steps M.main M.initialState M.initialState
          _ _ hp4_raw.evals_in_steps⟩, hp4_raw.steps_le_m⟩
      have hp5 := hunloadM y (delimit u).reverse []
      rw [𝒵              ] at hp5
      have hp6 := hrevOut y.reverse (delimit u).reverse []
      rw [𝒾                   , 𝒵              , 𝒽                  ] at hp6
      have hp7 := hrestore (delimit u).reverse y
      rw [𝒾                   , 𝒽                  ] at hp7
      have hchain := (((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
        _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5).trans _ _ _ _ _ _ hp6).trans _ _ _ _ _ _ hp7
      rw [← hinit, ← hhalt] at hchain
      let n := (pairEnc eα eβ (a, b)).length
      have hn : n = 2 * u.length + 1 + v.length := by
        change (delimit u ++ v).length = _
        rw [𝓨                 , length_delimit]
      have hvle : v.length ≤ n := by omega
      have htime_le : hg.time.eval v.length ≤ hg.time.eval n := poly_eval_mono hg.time hvle
      have hyle : y.length ≤ (outputPoly hg).eval n :=
        (output_length_le_outputPoly hg b).trans (poly_eval_mono (outputPoly hg) hvle)
      have hdel : (delimit u).length = 2 * u.length + 1 := length_delimit u
      have hbound :
          ((delimit u).length + 1) + ((y.length + 1) + ((y.length + 1) +
            (hg.time.eval v.length + ((v.length + 1) + ((v.length + 1) + (u.length + 1)))))) ≤
            T.eval n := by
        simp only [T, 𝓀                  , 𝓇                  , 𝓈                , 𝓉                ]
        omega
      exact evalsToInTime_mono hchain hbound }⟩

private theorem tm2_mapSnd_nonempty
    {α β γ : Type} {eα : α → List Bool} {eβ : β → List Bool} {eγ : γ → List Bool}
    {g : β → γ} (hg : Nonempty (TM2ComputableInPolyTime eβ eγ g)) :
    Nonempty (TM2ComputableInPolyTime (pairEnc eα eβ) (pairEnc eα eγ) (fun p => (p.1, g p.2))) := by
  obtain ⟨m⟩ := hg
  exact tm2_mapSnd m

end MapSecond

section UnaryPoly

private def mkH2 (s0 s1 : List Bool) : ∀ _ : Fin 2, List Bool
  | 0 => s0
  | 1 => s1

private lemma update_mkH2_0 (s0 s0' s1 : List Bool) :
    𝒦               (mkH2 s0 s1) 0 s0' = mkH2 s0' s1 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH2_1 (s0 s1 s1' : List Bool) :
    𝒦               (mkH2 s0 s1) 1 s1' = mkH2 s0 s1' := by
  funext k; fin_cases k <;> rfl

private def mkH4 (s0 s1 s2 s3 : List Bool) : ∀ _ : Fin 4, List Bool
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3

private lemma update_mkH4_0 (s0 s0' s1 s2 s3 : List Bool) :
    𝒦               (mkH4 s0 s1 s2 s3) 0 s0' = mkH4 s0' s1 s2 s3 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH4_1 (s0 s1 s1' s2 s3 : List Bool) :
    𝒦               (mkH4 s0 s1 s2 s3) 1 s1' = mkH4 s0 s1' s2 s3 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH4_2 (s0 s1 s2 s2' s3 : List Bool) :
    𝒦               (mkH4 s0 s1 s2 s3) 2 s2' = mkH4 s0 s1 s2' s3 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH4_3 (s0 s1 s2 s3 s3' : List Bool) :
    𝒦               (mkH4 s0 s1 s2 s3) 3 s3' = mkH4 s0 s1 s2 s3' := by
  funext k; fin_cases k <;> rfl

private theorem unary_const (c : ℕ) :
    Nonempty (TM2ComputableInPolyTime unaryEnc unaryEnc (fun _ : ℕ => c)) := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := fun _ =>
        .pop () (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.load (fun _ => none) (.goto fun _ => ()))
            (.load (fun _ => none) (pushList () (𝒜              c true) .halt))) }
  have hrun : ∀ n : ℕ,
      EvalsToInTime tm.step
        ⟨some (), none, fun _ => 𝒜              n true⟩
        (some ⟨none, none, fun _ => 𝒜              c true⟩)
        (n + 1) := by
    intro n
    induction n with
    | zero =>
        have hstep : tm.step ⟨some (), none, fun _ => []⟩ =
            some ⟨none, none, fun _ => 𝒜              c true⟩ := by
          change some (TM2.stepAux (tm.m ()) _ _) = _
          dsimp only [tm, TM2.stepAux]
          simp only [𝒪             , 𝒬            , 𝒩                 , cond_false]
          rw [stepAux_pushList]
          simp only [TM2.stepAux]
          congr 1; congr 1; funext k; cases k; simp
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ n ih =>
        have hstep : tm.step ⟨some (), none, fun _ => true :: 𝒜              n true⟩ =
            some ⟨some (), none, fun _ => 𝒜              n true⟩ := by
          change some (TM2.stepAux (tm.m ()) _ _) = _
          dsimp only [tm, TM2.stepAux]
          simp only [𝒞              , 𝒢             , 𝒥                 , cond_true]
          congr 1
        exact evalsToInTime_step hstep ih
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 𝒸            + 𝒯            1
    outputsFun := fun n => by
      have hinit : initList tm (𝒳        (Equiv.refl Bool).invFun (unaryEnc n)) =
          ⟨some (), none, fun _ => 𝒜              n true⟩ := by
        change initList tm (𝒳        id (𝒜              n true)) = _
        rw [𝓃          ]; rfl
      have hhalt : haltList tm (𝒳        (Equiv.refl Bool).invFun (unaryEnc c)) =
          ⟨none, none, fun _ => 𝒜              c true⟩ := by
        change haltList tm (𝒳        id (𝒜              c true)) = _
        rw [𝓃          ]; rfl
      have h := hrun n
      rw [← hinit, ← hhalt] at h
      have hbound : n + 1 ≤ (𝒸            + 𝒯            1).eval (unaryEnc n).length := by
        simp [unaryEnc]
      exact evalsToInTime_mono h hbound }⟩

private theorem unary_dup :
    Nonempty (TM2ComputableInPolyTime unaryEnc (pairEnc unaryEnc unaryEnc) (fun n : ℕ => (n, n))) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 1 (fun _ => true)
                  (.push 2 (fun _ => true)
                    (.load (fun _ => none) (.goto fun _ => 0))))
                (.push 2 (fun _ => false)
                  (.load (fun _ => none) (.goto fun _ => 1))))
        | 1 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 2 (fun _ => true)
                  (.push 2 (fun _ => true)
                    (.load (fun _ => none) (.goto fun _ => 1))))
                (.load (fun _ => none) .halt)) }
  have hp0 : ∀ (n m : ℕ),
      EvalsToInTime tm.step
        ⟨some 0, none, mkH3 (𝒜              n true) (𝒜              m true) (𝒜              m true)⟩
        (some ⟨some 1, none,
          mkH3 [] (𝒜              (n + m) true) (false :: 𝒜              (n + m) true)⟩)
        (n + 1) := by
    intro n
    induction n with
    | zero =>
        intro m
        have hstep : tm.step
            ⟨some 0, none, mkH3 [] (𝒜              m true) (𝒜              m true)⟩ =
            some ⟨some 1, none,
              mkH3 [] (𝒜              m true) (false :: 𝒜              m true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒪             , 𝒬            ,
            𝒩                 , cond_false, update_mkH3_0, update_mkH3_2]
          rfl
        simp only [𝓂           ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ n ih =>
        intro m
        have hstep : tm.step
            ⟨some 0, none,
              mkH3 (true :: 𝒜              n true) (𝒜              m true) (𝒜              m true)⟩ =
            some ⟨some 0, none,
              mkH3 (𝒜              n true) (𝒜              (m + 1) true) (𝒜              (m + 1) true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒞              , 𝒢             ,
            𝒥                 , cond_true, update_mkH3_0, update_mkH3_1, update_mkH3_2,
            𝒲                  ]
          rfl
        have hrest := ih (m + 1)
        have hadd : n + (m + 1) = n + 1 + m := by omega
        rw [hadd] at hrest
        exact evalsToInTime_step hstep hrest
  have hp1 : ∀ (k : ℕ) (acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH3 [] (𝒜              k true) (delimit [] ++ acc)⟩
        (some ⟨none, none, mkH3 [] [] (delimit (𝒜              k true) ++ acc)⟩)
        (k + 1) := by
    intro k
    induction k with
    | zero =>
        intro acc
        have hstep : tm.step ⟨some 1, none, mkH3 [] [] (delimit [] ++ acc)⟩ =
            some ⟨none, none, mkH3 [] [] (delimit [] ++ acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒪             , 𝒬            ,
            𝒩                 , cond_false, update_mkH3_1]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ k _ =>
        intro acc
        have hpush : ∀ (m : ℕ) (s : List Bool),
            EvalsToInTime tm.step
              ⟨some 1, none, mkH3 [] (𝒜              m true) s⟩
              (some ⟨none, none, mkH3 [] [] ((𝒜              m true).flatMap (fun b => [true, b]) ++ s)⟩)
              (m + 1) := by
          intro m
          induction m with
          | zero =>
              intro s
              have hs : tm.step ⟨some 1, none, mkH3 [] [] s⟩ = some ⟨none, none, mkH3 [] [] s⟩ := by
                simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒪             ,
                  𝒬            , 𝒩                 , cond_false, update_mkH3_1]
                rfl
              exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
          | succ m ihm =>
              intro s
              have hs : tm.step ⟨some 1, none, mkH3 [] (true :: 𝒜              m true) s⟩ =
                  some ⟨some 1, none, mkH3 [] (𝒜              m true) (true :: true :: s)⟩ := by
                simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒞              ,
                  𝒢             , 𝒥                 , cond_true, update_mkH3_1, update_mkH3_2]
                rfl
              have hr := ihm (true :: true :: s)
              have heq : (𝒜              m true).flatMap (fun b => [true, b]) ++ true :: true :: s =
                  (𝒜              (m + 1) true).flatMap (fun b => [true, b]) ++ s := by
                clear hs hr ihm
                induction m with
                | zero => rfl
                | succ m ih2 =>
                    simp only [𝒲                  , 𝓭                , 𝒴               ,
                      𝒰              ] at ih2 ⊢
                    rw [ih2]
              rw [heq] at hr
              exact evalsToInTime_step hs hr
        have h := hpush (k + 1) (delimit [] ++ acc)
        have hdel : (𝒜              (k + 1) true).flatMap (fun b => [true, b]) ++ (delimit [] ++ acc) =
            delimit (𝒜              (k + 1) true) ++ acc := by
          rw [← 𝓮                , ← delimit_append, 𝒵              ]
        rw [hdel] at h
        exact h
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 𝒯            2 * 𝒸            + 𝒯            2
    outputsFun := fun n => by
      have hinit : initList tm (𝒳        (Equiv.refl Bool).invFun (unaryEnc n)) =
          ⟨some 0, none, mkH3 (𝒜              n true) [] []⟩ := by
        change initList tm (𝒳        id (𝒜              n true)) = _
        rw [𝓃          ]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (𝒳        (Equiv.refl Bool).invFun (pairEnc unaryEnc unaryEnc (n, n))) =
          ⟨none, none, mkH3 [] [] (delimit (𝒜              n true) ++ 𝒜              n true)⟩ := by
        change haltList tm (𝒳        id (delimit (𝒜              n true) ++ 𝒜              n true)) = _
        rw [𝓃          ]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have h1 := hp0 n 0
      simp only [𝓆           , 𝒹                  ] at h1
      have h2 := hp1 n (𝒜              n true)
      have hchain := h1.trans _ _ _ _ _ _ h2
      rw [← hinit, ← hhalt] at hchain
      have hbound : n + 1 + (n + 1) ≤
          (𝒯            2 * 𝒸            + 𝒯            2).eval (unaryEnc n).length := by
        simp [unaryEnc]; omega
      exact evalsToInTime_mono hchain hbound }⟩

private theorem unary_swap :
    Nonempty (TM2ComputableInPolyTime (pairEnc unaryEnc unaryEnc) (pairEnc unaryEnc unaryEnc)
      (fun p : ℕ × ℕ => (p.2, p.1))) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v == some true)
                (.pop 0 (fun _ _ => none)
                  (.push 1 (fun _ => true) (.goto fun _ => 0)))
                (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 2 (fun _ => true) (.load (fun _ => none) (.goto fun _ => 1)))
                (.push 2 (fun _ => false) (.load (fun _ => none) (.goto fun _ => 2))))
        | 2 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 2 (fun _ => true)
                  (.push 2 (fun _ => true)
                    (.load (fun _ => none) (.goto fun _ => 2))))
                (.load (fun _ => none) .halt)) }
  have hp0 : ∀ (a m : ℕ) (rest : List Bool),
      EvalsToInTime tm.step
        ⟨some 0, none, mkH3 (delimit (𝒜              a true) ++ rest) (𝒜              m true) []⟩
        (some ⟨some 1, none, mkH3 rest (𝒜              (a + m) true) []⟩)
        (a + 1) := by
    intro a
    induction a with
    | zero =>
        intro m rest
        have hstep : tm.step
            ⟨some 0, none, mkH3 (delimit [] ++ rest) (𝒜              m true) []⟩ =
            some ⟨some 1, none, mkH3 rest (𝒜              m true) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, 𝒴               ,
            𝒰              , mkH3, 𝒞              , 𝒢             , update_mkH3_0]
          rfl
        simp only [𝓂           ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ a ih =>
        intro m rest
        have hstep : tm.step
            ⟨some 0, none,
              mkH3 (delimit (true :: 𝒜              a true) ++ rest) (𝒜              m true) []⟩ =
            some ⟨some 0, none,
              mkH3 (delimit (𝒜              a true) ++ rest) (𝒜              (m + 1) true) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, 𝒴               , mkH3,
            𝒞              , 𝒢             , beq_self_eq_true, cond_true, update_mkH3_0,
            update_mkH3_1, 𝒲                  ]
          rfl
        have hrest := ih (m + 1) rest
        have hadd : a + (m + 1) = a + 1 + m := by omega
        rw [hadd] at hrest
        exact evalsToInTime_step hstep hrest
  have hp1 : ∀ (a m : ℕ) (s0 : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH3 s0 (𝒜              a true) (𝒜              m true)⟩
        (some ⟨some 2, none, mkH3 s0 [] (false :: 𝒜              (a + m) true)⟩)
        (a + 1) := by
    intro a
    induction a with
    | zero =>
        intro m s0
        have hstep : tm.step ⟨some 1, none, mkH3 s0 [] (𝒜              m true)⟩ =
            some ⟨some 2, none, mkH3 s0 [] (false :: 𝒜              m true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒪             , 𝒬            ,
            𝒩                 , cond_false, update_mkH3_1, update_mkH3_2]
          rfl
        simp only [𝓂           ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ a ih =>
        intro m s0
        have hstep : tm.step
            ⟨some 1, none, mkH3 s0 (true :: 𝒜              a true) (𝒜              m true)⟩ =
            some ⟨some 1, none, mkH3 s0 (𝒜              a true) (𝒜              (m + 1) true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒞              , 𝒢             ,
            𝒥                 , cond_true, update_mkH3_1, update_mkH3_2, 𝒲                  ]
          rfl
        have hrest := ih (m + 1) s0
        have hadd : a + (m + 1) = a + 1 + m := by omega
        rw [hadd] at hrest
        exact evalsToInTime_step hstep hrest
  have hp2 : ∀ (b : ℕ) (s : List Bool),
      EvalsToInTime tm.step
        ⟨some 2, none, mkH3 (𝒜              b true) [] s⟩
        (some ⟨none, none, mkH3 [] [] ((𝒜              b true).flatMap (fun x => [true, x]) ++ s)⟩)
        (b + 1) := by
    intro b
    induction b with
    | zero =>
        intro s
        have hstep : tm.step ⟨some 2, none, mkH3 [] [] s⟩ = some ⟨none, none, mkH3 [] [] s⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒪             , 𝒬            ,
            𝒩                 , cond_false, update_mkH3_0]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ b ih =>
        intro s
        have hstep : tm.step ⟨some 2, none, mkH3 (true :: 𝒜              b true) [] s⟩ =
            some ⟨some 2, none, mkH3 (𝒜              b true) [] (true :: true :: s)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒞              , 𝒢             ,
            𝒥                 , cond_true, update_mkH3_0, update_mkH3_2]
          rfl
        have hrest := ih (true :: true :: s)
        have heq : (𝒜              b true).flatMap (fun x => [true, x]) ++ true :: true :: s =
            (𝒜              (b + 1) true).flatMap (fun x => [true, x]) ++ s := by
          clear hstep hrest ih
          induction b with
          | zero => rfl
          | succ b ih2 =>
              simp only [𝒲                  , 𝓭                , 𝒴               ,
                𝒰              ] at ih2 ⊢
              rw [ih2]
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 𝒯            2 * 𝒸            + 𝒯            3
    outputsFun := fun p => by
      rcases p with ⟨a, b⟩
      have hinit : initList tm (𝒳        (Equiv.refl Bool).invFun (pairEnc unaryEnc unaryEnc (a, b))) =
          ⟨some 0, none, mkH3 (delimit (𝒜              a true) ++ 𝒜              b true) [] []⟩ := by
        change initList tm (𝒳        id _) = _
        rw [𝓃          ]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (𝒳        (Equiv.refl Bool).invFun (pairEnc unaryEnc unaryEnc (b, a))) =
          ⟨none, none, mkH3 [] [] (delimit (𝒜              b true) ++ 𝒜              a true)⟩ := by
        change haltList tm (𝒳        id _) = _
        rw [𝓃          ]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have h1 := hp0 a 0 (𝒜              b true)
      have h2 := hp1 a 0 (𝒜              b true)
      simp only [𝓆           , 𝒹                  ] at h1 h2
      have h3 := hp2 b (false :: 𝒜              a true)
      have hdel : (𝒜              b true).flatMap (fun x => [true, x]) ++ (false :: 𝒜              a true) =
          delimit (𝒜              b true) ++ 𝒜              a true := by
        change _ ++ (delimit [] ++ 𝒜              a true) = _
        rw [← 𝓮                , ← delimit_append, 𝒵              ]
      rw [hdel] at h3
      have hchain := (h1.trans _ _ _ _ _ _ h2).trans _ _ _ _ _ _ h3
      rw [← hinit, ← hhalt] at hchain
      have hlen : (pairEnc unaryEnc unaryEnc (a, b)).length = 2 * a + 1 + b := by
        simp [pairEnc, unaryEnc, length_delimit]
      have hbound : b + 1 + (a + 1 + (a + 1)) ≤
          (𝒯            2 * 𝒸            + 𝒯            3).eval
            (pairEnc unaryEnc unaryEnc (a, b)).length := by
        rw [hlen]; simp; omega
      exact evalsToInTime_mono hchain hbound }⟩

private theorem unary_add_pair :
    Nonempty (TM2ComputableInPolyTime (pairEnc unaryEnc unaryEnc) unaryEnc
      (fun p : ℕ × ℕ => p.1 + p.2)) := by
  let tm : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 1
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v == some true)
                (.pop 0 (fun _ _ => none)
                  (.push 1 (fun _ => true) (.goto fun _ => 0)))
                (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 1 (fun _ => true) (.load (fun _ => none) (.goto fun _ => 1)))
                (.load (fun _ => none) .halt)) }
  have hp0 : ∀ (a m : ℕ) (rest : List Bool),
      EvalsToInTime tm.step
        ⟨some 0, none, mkH2 (delimit (𝒜              a true) ++ rest) (𝒜              m true)⟩
        (some ⟨some 1, none, mkH2 rest (𝒜              (a + m) true)⟩)
        (a + 1) := by
    intro a
    induction a with
    | zero =>
        intro m rest
        have hstep : tm.step ⟨some 0, none, mkH2 (delimit [] ++ rest) (𝒜              m true)⟩ =
            some ⟨some 1, none, mkH2 rest (𝒜              m true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, 𝒴               ,
            𝒰              , mkH2, 𝒞              , 𝒢             , update_mkH2_0]
          rfl
        simp only [𝓂           ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ a ih =>
        intro m rest
        have hstep : tm.step
            ⟨some 0, none, mkH2 (delimit (true :: 𝒜              a true) ++ rest) (𝒜              m true)⟩ =
            some ⟨some 0, none,
              mkH2 (delimit (𝒜              a true) ++ rest) (𝒜              (m + 1) true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, 𝒴               , mkH2,
            𝒞              , 𝒢             , beq_self_eq_true, cond_true, update_mkH2_0,
            update_mkH2_1, 𝒲                  ]
          rfl
        have hrest := ih (m + 1) rest
        have hadd : a + (m + 1) = a + 1 + m := by omega
        rw [hadd] at hrest
        exact evalsToInTime_step hstep hrest
  have hp1 : ∀ (b m : ℕ),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH2 (𝒜              b true) (𝒜              m true)⟩
        (some ⟨none, none, mkH2 [] (𝒜              (b + m) true)⟩)
        (b + 1) := by
    intro b
    induction b with
    | zero =>
        intro m
        have hstep : tm.step ⟨some 1, none, mkH2 [] (𝒜              m true)⟩ =
            some ⟨none, none, mkH2 [] (𝒜              m true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, 𝒪             , 𝒬            ,
            𝒩                 , cond_false, update_mkH2_0]
          rfl
        simp only [𝓂           ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ b ih =>
        intro m
        have hstep : tm.step
            ⟨some 1, none, mkH2 (true :: 𝒜              b true) (𝒜              m true)⟩ =
            some ⟨some 1, none, mkH2 (𝒜              b true) (𝒜              (m + 1) true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, 𝒞              , 𝒢             ,
            𝒥                 , cond_true, update_mkH2_0, update_mkH2_1, 𝒲                  ]
          rfl
        have hrest := ih (m + 1)
        have hadd : b + (m + 1) = b + 1 + m := by omega
        rw [hadd] at hrest
        exact evalsToInTime_step hstep hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 𝒸            + 𝒯            2
    outputsFun := fun p => by
      rcases p with ⟨a, b⟩
      have hinit : initList tm (𝒳        (Equiv.refl Bool).invFun (pairEnc unaryEnc unaryEnc (a, b))) =
          ⟨some 0, none, mkH2 (delimit (𝒜              a true) ++ 𝒜              b true) []⟩ := by
        change initList tm (𝒳        id _) = _
        rw [𝓃          ]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (𝒳        (Equiv.refl Bool).invFun (unaryEnc (a + b))) =
          ⟨none, none, mkH2 [] (𝒜              (a + b) true)⟩ := by
        change haltList tm (𝒳        id _) = _
        rw [𝓃          ]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have h1 := hp0 a 0 (𝒜              b true)
      simp only [𝓆           , 𝒹                  ] at h1
      have h2 := hp1 b a
      rw [𝓖            b a] at h2
      have hchain := h1.trans _ _ _ _ _ _ h2
      rw [← hinit, ← hhalt] at hchain
      have hlen : (pairEnc unaryEnc unaryEnc (a, b)).length = 2 * a + 1 + b := by
        simp [pairEnc, unaryEnc, length_delimit]
      have hbound : b + 1 + (a + 1) ≤
          (𝒸            + 𝒯            2).eval (pairEnc unaryEnc unaryEnc (a, b)).length := by
        rw [hlen]; simp; omega
      exact evalsToInTime_mono hchain hbound }⟩

private theorem unary_mul_pair :
    Nonempty (TM2ComputableInPolyTime (pairEnc unaryEnc unaryEnc) unaryEnc
      (fun p : ℕ × ℕ => p.1 * p.2)) := by
  let tm : FinTM2 :=
    { K := Fin 4
      k₀ := 0
      k₁ := 3
      Γ := fun _ => Bool
      Λ := Fin 5
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v == some true)
                (.pop 0 (fun _ _ => none)
                  (.push 1 (fun _ => true) (.goto fun _ => 0)))
                (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.load (fun _ => none) (.goto fun _ => 2))
                (.load (fun _ => none) (.goto fun _ => 4)))
        | 2 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 2 (fun _ => true)
                  (.push 3 (fun _ => true)
                    (.load (fun _ => none) (.goto fun _ => 2))))
                (.load (fun _ => none) (.goto fun _ => 3)))
        | 3 =>
            .pop 2 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 0 (fun _ => true) (.load (fun _ => none) (.goto fun _ => 3)))
                (.load (fun _ => none) (.goto fun _ => 1)))
        | 4 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.load (fun _ => none) (.goto fun _ => 4))
                (.load (fun _ => none) .halt)) }
  have hp0 : ∀ (a m : ℕ) (rest : List Bool),
      EvalsToInTime tm.step
        ⟨some 0, none, mkH4 (delimit (𝒜              a true) ++ rest) (𝒜              m true) [] []⟩
        (some ⟨some 1, none, mkH4 rest (𝒜              (a + m) true) [] []⟩)
        (a + 1) := by
    intro a
    induction a with
    | zero =>
        intro m rest
        have hstep : tm.step
            ⟨some 0, none, mkH4 (delimit [] ++ rest) (𝒜              m true) [] []⟩ =
            some ⟨some 1, none, mkH4 rest (𝒜              m true) [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, 𝒴               ,
            𝒰              , mkH4, 𝒞              , 𝒢             , update_mkH4_0]
          rfl
        simp only [𝓂           ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ a ih =>
        intro m rest
        have hstep : tm.step
            ⟨some 0, none,
              mkH4 (delimit (true :: 𝒜              a true) ++ rest) (𝒜              m true) [] []⟩ =
            some ⟨some 0, none,
              mkH4 (delimit (𝒜              a true) ++ rest) (𝒜              (m + 1) true) [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, 𝒴               , mkH4,
            𝒞              , 𝒢             , beq_self_eq_true, cond_true, update_mkH4_0,
            update_mkH4_1, 𝒲                  ]
          rfl
        have hrest := ih (m + 1) rest
        have hadd : a + (m + 1) = a + 1 + m := by omega
        rw [hadd] at hrest
        exact evalsToInTime_step hstep hrest
  have hcopyB : ∀ (b c acc : ℕ) (s1 : List Bool),
      EvalsToInTime tm.step
        ⟨some 2, none, mkH4 (𝒜              b true) s1 (𝒜              c true) (𝒜              acc true)⟩
        (some ⟨some 3, none, mkH4 [] s1 (𝒜              (b + c) true) (𝒜              (b + acc) true)⟩)
        (b + 1) := by
    intro b
    induction b with
    | zero =>
        intro c acc s1
        have hstep : tm.step
            ⟨some 2, none, mkH4 [] s1 (𝒜              c true) (𝒜              acc true)⟩ =
            some ⟨some 3, none, mkH4 [] s1 (𝒜              c true) (𝒜              acc true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, 𝒪             , 𝒬            ,
            𝒩                 , cond_false, update_mkH4_0]
          rfl
        simp only [𝓂           ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ b ih =>
        intro c acc s1
        have hstep : tm.step
            ⟨some 2, none,
              mkH4 (true :: 𝒜              b true) s1 (𝒜              c true) (𝒜              acc true)⟩ =
            some ⟨some 2, none,
              mkH4 (𝒜              b true) s1 (𝒜              (c + 1) true) (𝒜              (acc + 1) true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, 𝒞              , 𝒢             ,
            𝒥                 , cond_true, update_mkH4_0, update_mkH4_2, update_mkH4_3,
            𝒲                  ]
          rfl
        have hrest := ih (c + 1) (acc + 1) s1
        have h1 : b + (c + 1) = b + 1 + c := by omega
        have h2 : b + (acc + 1) = b + 1 + acc := by omega
        rw [h1, h2] at hrest
        exact evalsToInTime_step hstep hrest
  have hrestoreB : ∀ (b c : ℕ) (s1 s3 : List Bool),
      EvalsToInTime tm.step
        ⟨some 3, none, mkH4 (𝒜              c true) s1 (𝒜              b true) s3⟩
        (some ⟨some 1, none, mkH4 (𝒜              (b + c) true) s1 [] s3⟩)
        (b + 1) := by
    intro b
    induction b with
    | zero =>
        intro c s1 s3
        have hstep : tm.step ⟨some 3, none, mkH4 (𝒜              c true) s1 [] s3⟩ =
            some ⟨some 1, none, mkH4 (𝒜              c true) s1 [] s3⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, 𝒪             , 𝒬            ,
            𝒩                 , cond_false, update_mkH4_2]
          rfl
        simp only [𝓂           ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ b ih =>
        intro c s1 s3
        have hstep : tm.step
            ⟨some 3, none, mkH4 (𝒜              c true) s1 (true :: 𝒜              b true) s3⟩ =
            some ⟨some 3, none, mkH4 (𝒜              (c + 1) true) s1 (𝒜              b true) s3⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, 𝒞              , 𝒢             ,
            𝒥                 , cond_true, update_mkH4_2, update_mkH4_0, 𝒲                  ]
          rfl
        have hrest := ih (c + 1) s1 s3
        have h1 : b + (c + 1) = b + 1 + c := by omega
        rw [h1] at hrest
        exact evalsToInTime_step hstep hrest
  have houter : ∀ (a b acc : ℕ),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH4 (𝒜              b true) (𝒜              a true) [] (𝒜              acc true)⟩
        (some ⟨some 4, none, mkH4 (𝒜              b true) [] [] (𝒜              (a * b + acc) true)⟩)
        (a * (2 * b + 3) + 1) := by
    intro a
    induction a with
    | zero =>
        intro b acc
        have hstep : tm.step
            ⟨some 1, none, mkH4 (𝒜              b true) [] [] (𝒜              acc true)⟩ =
            some ⟨some 4, none, mkH4 (𝒜              b true) [] [] (𝒜              acc true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, 𝒪             , 𝒬            ,
            𝒩                 , cond_false, update_mkH4_1]
          rfl
        simp only [𝓂           , 𝓵           ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ a ih =>
        intro b acc
        have hstep : tm.step
            ⟨some 1, none,
              mkH4 (𝒜              b true) (true :: 𝒜              a true) [] (𝒜              acc true)⟩ =
            some ⟨some 2, none,
              mkH4 (𝒜              b true) (𝒜              a true) [] (𝒜              acc true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, 𝒞              , 𝒢             ,
            𝒥                 , cond_true, update_mkH4_1]
          rfl
        have h1 := hcopyB b 0 acc (𝒜              a true)
        simp only [𝓆           , 𝒹                  ] at h1
        have h2 := hrestoreB b 0 (𝒜              a true) (𝒜              (b + acc) true)
        simp only [𝓆           , 𝒹                  ] at h2
        have h3 := ih b (b + acc)
        have hmul : a * b + (b + acc) = (a + 1) * b + acc := by ring
        rw [hmul] at h3
        have hchain := evalsToInTime_step hstep ((h1.trans _ _ _ _ _ _ h2).trans _ _ _ _ _ _ h3)
        have hbound : a * (2 * b + 3) + 1 + (b + 1 + (b + 1)) + 1 ≤ (a + 1) * (2 * b + 3) + 1 := by
          ring_nf; omega
        exact evalsToInTime_mono hchain hbound
  have hdrain : ∀ (b : ℕ) (s3 : List Bool),
      EvalsToInTime tm.step
        ⟨some 4, none, mkH4 (𝒜              b true) [] [] s3⟩
        (some ⟨none, none, mkH4 [] [] [] s3⟩)
        (b + 1) := by
    intro b
    induction b with
    | zero =>
        intro s3
        have hstep : tm.step ⟨some 4, none, mkH4 [] [] [] s3⟩ =
            some ⟨none, none, mkH4 [] [] [] s3⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, 𝒪             , 𝒬            ,
            𝒩                 , cond_false, update_mkH4_0]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ b ih =>
        intro s3
        have hstep : tm.step ⟨some 4, none, mkH4 (true :: 𝒜              b true) [] [] s3⟩ =
            some ⟨some 4, none, mkH4 (𝒜              b true) [] [] s3⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, 𝒞              , 𝒢             ,
            𝒥                 , cond_true, update_mkH4_0]
          rfl
        exact evalsToInTime_step hstep (ih s3)
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 𝒯            2 * 𝒸            ^ 2 + 𝒯            5 * 𝒸            + 𝒯            3
    outputsFun := fun p => by
      rcases p with ⟨a, b⟩
      have hinit : initList tm (𝒳        (Equiv.refl Bool).invFun (pairEnc unaryEnc unaryEnc (a, b))) =
          ⟨some 0, none, mkH4 (delimit (𝒜              a true) ++ 𝒜              b true) [] [] []⟩ := by
        change initList tm (𝒳        id _) = _
        rw [𝓃          ]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (𝒳        (Equiv.refl Bool).invFun (unaryEnc (a * b))) =
          ⟨none, none, mkH4 [] [] [] (𝒜              (a * b) true)⟩ := by
        change haltList tm (𝒳        id _) = _
        rw [𝓃          ]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have h1 := hp0 a 0 (𝒜              b true)
      have h2 := houter a b 0
      simp only [𝓆           , 𝒹                  ] at h1 h2
      have h3 := hdrain b (𝒜              (a * b) true)
      have hchain := (h1.trans _ _ _ _ _ _ h2).trans _ _ _ _ _ _ h3
      rw [← hinit, ← hhalt] at hchain
      let n := (pairEnc unaryEnc unaryEnc (a, b)).length
      have hn : n = 2 * a + 1 + b := by simp [n, pairEnc, unaryEnc, length_delimit]
      have ha : a ≤ n := by omega
      have hb : b ≤ n := by omega
      have hab : a * b ≤ n * n := Nat.mul_le_mul ha hb
      have hbound : b + 1 + (a * (2 * b + 3) + 1 + (a + 1)) ≤
          (𝒯            2 * 𝒸            ^ 2 + 𝒯            5 * 𝒸            + 𝒯            3).eval n := by
        simp only [𝓀                  , 𝓇                  , 𝓈                , 𝓉                , sq]
        have hstep1 : a * (2 * b + 3) = 2 * (a * b) + 3 * a := by ring
        omega
      exact evalsToInTime_mono hchain hbound }⟩

private theorem unary_comb {f g : ℕ → ℕ} {op : ℕ × ℕ → ℕ}
    (hf : Nonempty (TM2ComputableInPolyTime unaryEnc unaryEnc f))
    (hg : Nonempty (TM2ComputableInPolyTime unaryEnc unaryEnc g))
    (hop : Nonempty (TM2ComputableInPolyTime (pairEnc unaryEnc unaryEnc) unaryEnc op)) :
    Nonempty (TM2ComputableInPolyTime unaryEnc unaryEnc (fun n => op (f n, g n))) := by
  have h1 := tm2_comp_nonempty unary_dup (tm2_mapSnd_nonempty (eα := unaryEnc) hf)
  have h2 := tm2_comp_nonempty h1 unary_swap
  have h3 := tm2_comp_nonempty h2 (tm2_mapSnd_nonempty (eα := unaryEnc) hg)
  exact tm2_comp_nonempty h3 hop

private theorem unary_pow (k : ℕ) :
    Nonempty (TM2ComputableInPolyTime unaryEnc unaryEnc (fun n : ℕ => n ^ k)) := by
  induction k with
  | zero => simpa using unary_const 1
  | succ k ih =>
      have hid : Nonempty (TM2ComputableInPolyTime unaryEnc unaryEnc (fun n : ℕ => n)) :=
        ⟨idComputableInPolyTime unaryEnc⟩
      have h := unary_comb ih hid unary_mul_pair
      simpa [pow_succ] using h

private theorem unary_eval_poly (p : Polynomial ℕ) :
    Nonempty (TM2ComputableInPolyTime unaryEnc unaryEnc (fun n : ℕ => p.eval n)) := by
  induction p using 𝓘                        with
  | add f g ihf ihg =>
      simpa only [𝓀                  ] using unary_comb ihf ihg unary_add_pair
  | monomial k c =>
      simpa only [𝓙                       ] using
        unary_comb (unary_const c) (unary_pow k) unary_mul_pair

end UnaryPoly

section ProjFstAndPSubsetBPP

private theorem tm2_projFst
    {α β : Type} {eα : α → List Bool} {eβ : β → List Bool} :
    Nonempty (TM2ComputableInPolyTime (pairEnc eα eβ) eα (Prod.fst : α × β → α)) := by
  let tm : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v == some true)
                (.pop 0 (fun _ o => o)
                  (.push 1 (fun v => v.getD false)
                    (.load (fun _ => none) (.goto fun _ => 0))))
                (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.load (fun _ => none) (.goto fun _ => 1))
                (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 0 (fun v => v.getD false)
                  (.load (fun _ => none) (.goto fun _ => 2)))
                (.load (fun _ => none) .halt)) }
  have hp0 : ∀ (u rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 0, none, mkH2 (delimit u ++ rest) acc⟩
        (some ⟨some 1, none, mkH2 rest (u.reverse ++ acc)⟩)
        (u.length + 1) := by
    intro u
    induction u with
    | nil =>
        intro rest acc
        have hstep : tm.step ⟨some 0, none, mkH2 (delimit [] ++ rest) acc⟩ =
            some ⟨some 1, none, mkH2 rest acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, 𝒴               ,
            𝒰              , mkH2, 𝒞              , 𝒢             , update_mkH2_0]
          rfl
        simp only [𝒷               , 𝒰              , 𝒻              ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b u ih =>
        intro rest acc
        have hstep : tm.step ⟨some 0, none, mkH2 (delimit (b :: u) ++ rest) acc⟩ =
            some ⟨some 0, none, mkH2 (delimit u ++ rest) (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, 𝒴               ,
            mkH2, 𝒞              , 𝒢             , beq_self_eq_true, cond_true,
            update_mkH2_0, update_mkH2_1, 𝒱               ]
          rfl
        have hrest := ih rest (b :: acc)
        have hrev : u.reverse ++ b :: acc = (b :: u).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hp1 : ∀ (rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH2 rest acc⟩
        (some ⟨some 2, none, mkH2 [] acc⟩)
        (rest.length + 1) := by
    intro rest
    induction rest with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some 1, none, mkH2 [] acc⟩ =
            some ⟨some 2, none, mkH2 [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, 𝒪             ,
            𝒬            , 𝒩                 , cond_false, update_mkH2_0]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b rest ih =>
        intro acc
        have hstep : tm.step ⟨some 1, none, mkH2 (b :: rest) acc⟩ =
            some ⟨some 1, none, mkH2 rest acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, 𝒞              ,
            𝒢             , 𝒥                 , cond_true, update_mkH2_0]
          rfl
        exact evalsToInTime_step hstep (ih acc)
  have hp2 : ∀ (s acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 2, none, mkH2 acc s⟩
        (some ⟨none, none, mkH2 (s.reverse ++ acc) []⟩)
        (s.length + 1) := by
    intro s
    induction s with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some 2, none, mkH2 acc []⟩ =
            some ⟨none, none, mkH2 acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, 𝒪             ,
            𝒬            , 𝒩                 , cond_false, update_mkH2_1]
          rfl
        simp only [𝒷               , 𝒰              , 𝒻              ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s ih =>
        intro acc
        have hstep : tm.step ⟨some 2, none, mkH2 acc (b :: s)⟩ =
            some ⟨some 2, none, mkH2 (b :: acc) s⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, 𝒞              ,
            𝒢             , 𝒥                 , cond_true, 𝒱               ,
            update_mkH2_1, update_mkH2_0]
          rfl
        have hrest := ih (b :: acc)
        have hrev : s.reverse ++ b :: acc = (b :: s).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 𝒸            + 𝒯            2
    outputsFun := fun p => by
      rcases p with ⟨a, b⟩
      let u := eα a
      let v := eβ b
      have hinit : initList tm (𝒳        (Equiv.refl Bool).invFun (pairEnc eα eβ (a, b))) =
          ⟨some 0, none, mkH2 (delimit u ++ v) []⟩ := by
        change initList tm (𝒳        id _) = _
        rw [𝓃          ]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (𝒳        (Equiv.refl Bool).invFun u) =
          ⟨none, none, mkH2 u []⟩ := by
        change haltList tm (𝒳        id _) = _
        rw [𝓃          ]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have h1 := hp0 u v []
      simp only [𝒵              ] at h1
      have h2 := hp1 v u.reverse
      have h3 := hp2 u.reverse []
      simp only [𝒾                   , 𝒵              , 𝒽                  ] at h3
      have hchain := (h1.trans _ _ _ _ _ _ h2).trans _ _ _ _ _ _ h3
      rw [← hinit, ← hhalt] at hchain
      have hlen : (pairEnc eα eβ (a, b)).length = 2 * u.length + 1 + v.length := by
        simp [pairEnc, u, v, length_delimit]
      have hbound : u.length + 1 + (v.length + 1 + (u.length + 1)) ≤
          (𝒸            + 𝒯            2).eval (pairEnc eα eβ (a, b)).length := by
        rw [hlen]; simp; omega
      exact evalsToInTime_mono hchain hbound }⟩

private lemma p_subset_bpp : ComplexityTheory.P ⊆ ComplexityTheory.BPP := by
  intro L hL
  have hR : IsPolyTime (fun q : List Bool × List Bool => L q.1) :=
    tm2_comp_nonempty (tm2_projFst (eα := bitEncode) (eβ := bitEncode)) hL
  refine ⟨0, fun q => L q.1, hR, fun x => ?_⟩
  simp
  norm_num

end ProjFstAndPSubsetBPP

section AmplificationMath

private def countBlocks (x : List Bool) (d : ℕ) (R : (List Bool × List Bool) → Bool) :
    ℕ → List Bool → ℕ
  | 0, _ => 0
  | k + 1, w => (if R (x, w.take d) = true then 1 else 0) + countBlocks x d R k (w.drop d)

private def missBlocks (x : List Bool) (d : ℕ) (R : (List Bool × List Bool) → Bool) :
    ℕ → List Bool → ℕ
  | 0, _ => 0
  | k + 1, w => (if R (x, w.take d) = false then 1 else 0) + missBlocks x d R k (w.drop d)

private lemma countBlocks_add_missBlocks (x : List Bool) (d : ℕ)
    (R : (List Bool × List Bool) → Bool) :
    ∀ k w, countBlocks x d R k w + missBlocks x d R k w = k
  | 0, _ => rfl
  | k + 1, w => by
      simp only [countBlocks, missBlocks]
      have ih := countBlocks_add_missBlocks x d R k (w.drop d)
      cases R (x, w.take d) <;> simp <;> omega

private lemma take_ofFn_mul {k d : ℕ} (r : Fin ((k + 1) * d) → Bool) :
    (𝓁         r).take d =
      𝓁         (fun j : Fin d => r ⟨j.1, lt_of_lt_of_le j.isLt (𝓎                      d (𝓢            k))⟩) := by
  refine 𝓰                ?_ ?_
  · simp [Nat.min_eq_left (𝓎                      d (𝓢            k))]
  · intro i hi1 hi2
    simp only [𝔈                , 𝓬                ]

private lemma drop_ofFn_mul {k d : ℕ} (r : Fin ((k + 1) * d) → Bool) :
    (𝓁         r).drop d =
      𝓁         (fun t : Fin (k * d) => r ⟨d + t.1, by have := t.isLt; rw [𝓌           ]; omega⟩) := by
  refine 𝓰                ?_ ?_
  · simp [𝓌           ]
  · intro i hi1 hi2
    simp only [𝔉                , 𝓬                ]

private lemma countBlocks_ofFn (x : List Bool) (d : ℕ) (R : (List Bool × List Bool) → Bool) :
    ∀ (k : ℕ) (r : Fin (k * d) → Bool),
      countBlocks x d R k (𝓁         r) =
        ∑ i : Fin k,
          if R (x, 𝓁         fun j : Fin d =>
            r ⟨i.1 * d + j.1, by nlinarith [i.isLt, j.isLt]⟩) = true
          then 1 else 0
  | 0, r => by simp [countBlocks]
  | k + 1, r => by
      simp only [countBlocks, take_ofFn_mul, drop_ofFn_mul, Fin.sum_univ_succ]
      rw [countBlocks_ofFn x d R k]
      have hhead : (fun j : Fin d => r ⟨j.1, lt_of_lt_of_le j.isLt (𝓎                      d (𝓢            k))⟩) =
          (fun j : Fin d => r ⟨(0 : Fin (k + 1)).1 * d + j.1, by nlinarith [(0 : Fin (k + 1)).isLt, j.isLt]⟩) := by
        funext j; congr 1; apply Fin.ext; simp
      rw [hhead]
      congr 1
      refine 𝓽                rfl fun i _ => ?_
      have htail : (fun j : Fin d => r ⟨d + (i.1 * d + j.1), by
            have := i.isLt; have := j.isLt; rw [𝓌           ]; nlinarith⟩) =
          (fun j : Fin d => r ⟨i.succ.1 * d + j.1, by nlinarith [i.succ.isLt, j.isLt]⟩) := by
        funext j; congr 1; apply Fin.ext; simp [𝓌           ]; omega
      rw [htail]

private def splitFinEquiv (m d : ℕ) : (Fin (m * d) → Bool) ≃ (Fin m → Fin d → Bool) where
  toFun r i j := r ⟨i.1 * d + j.1, by nlinarith [i.isLt, j.isLt]⟩
  invFun f t :=
    if hd : d = 0 then
      absurd t.isLt (by subst hd; simp)
    else
      f ⟨t.1 / d, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.isLt (𝓶            m d))⟩
        ⟨t.1 % d, Nat.mod_lt _ (𝓫                  hd)⟩
  left_inv r := by
    funext t
    by_cases hd : d = 0
    · exact absurd t.isLt (by subst hd; simp)
    · simp only [dif_neg hd]
      congr 1
      exact Fin.ext (Nat.div_add_mod' t.1 d)
  right_inv f := by
    funext i j
    have hd : d ≠ 0 := by rintro rfl; exact 𝓱               _ j.isLt
    have hd_pos : 0 < d := 𝓫                  hd
    simp only [dif_neg hd]
    have hdiv : (i.1 * d + j.1) / d = i.1 := by
      rw [𝓖           , Nat.add_mul_div_right _ _ hd_pos, Nat.div_eq_of_lt j.isLt, 𝓂           ]
    have hmod : (i.1 * d + j.1) % d = j.1 := by
      rw [𝓖           , Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    congr 1
    · exact Fin.ext hdiv
    · exact Fin.ext hmod

private lemma prod_ite_two_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (P : ι → Prop)
    [DecidablePred P] :
    (∏ i ∈ s, if P i then (2 : ℕ) else 1) = 2 ^ (s.filter P).card := by
  induction s using 𝔁                   with
  | empty => simp
  | @insert a s ha ih =>
      rw [𝓿                  ha, ih]
      by_cases hPa : P a
      · rw [if_pos hPa, 𝓠                   , if_pos hPa,
          𝔂                            (by simp [ha]), pow_succ']
      · rw [if_neg hPa, 𝓠                   , if_neg hPa, one_mul]

private lemma sum_prod_pi {α : Type*} [Fintype α] [DecidableEq α] (w : α → ℕ) (m : ℕ) :
    (∑ f : Fin m → α, ∏ i : Fin m, w (f i)) = (∑ a : α, w a) ^ m := by
  exact (𝓺                (fun (_ : Fin m) a => w a)).symm.trans (by simp)

private lemma pow_three_odd (K : ℕ) : 3 ^ (2 * K + 1) = 3 * 9 ^ K := by
  rw [pow_succ', pow_mul]
  norm_num

private lemma pow_four_odd (K : ℕ) : 4 ^ (2 * K + 1) = (2 * 8 ^ K) * 2 ^ (K + 1) := by
  have h1 : 4 ^ (2 * K + 1) = 2 ^ (4 * K + 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1
    omega
  have h2 : (2 * 8 ^ K) * 2 ^ (K + 1) = 2 ^ (4 * K + 2) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, mul_assoc, ← pow_add, ← pow_succ']
    congr 1
    omega
  exact h1.trans h2.symm

private lemma amp_bad_bound (n d : ℕ) (b : (Fin d → Bool) → Bool)
    (hB : 3 * (𝒶.filter           fun r : Fin d → Bool => b r = true).card ≤ 2 ^ d) :
    2 ^ (n + 2) *
      (𝒶.filter           fun f : Fin (12 * n + 25) → (Fin d → Bool) =>
        6 * n + 13 ≤ (𝒶.filter           fun i => b (f i) = true).card).card ≤
      2 ^ ((12 * n + 25) * d) := by
  set K := 6 * (n + 2)
  set m := 2 * K + 1
  have hm_eq : m = 12 * n + 25 := by dsimp [m, K]; omega
  have hK_eq : K + 1 = 6 * n + 13 := by dsimp [K]; omega
  rw [← hm_eq, ← hK_eq]
  set B := (𝒶.filter           fun r : Fin d → Bool => b r = true).card
  set Bad := 𝒶.filter           fun f : Fin m → (Fin d → Bool) =>
    K + 1 ≤ (𝒶.filter           fun i => b (f i) = true).card
  let w : (Fin d → Bool) → ℕ := fun r => if b r = true then 2 else 1
  have hsum_w : (∑ r : Fin d → Bool, w r) = 2 ^ d + B := by
    have hsplit : ∀ r : Fin d → Bool, w r = 1 + (if b r = true then 1 else 0) := by
      intro r; dsimp [w]; split_ifs <;> rfl
    simp_rw [hsplit, 𝓾                     ]
    have h1 : (∑ _r : Fin d → Bool, (1 : ℕ)) = 2 ^ d := by
      simp [𝓓                ]
    have h2 : (∑ r : Fin d → Bool, if b r = true then (1 : ℕ) else 0) = B := by
      dsimp only [B]; rw [𝓥                 ]
    rw [h1, h2]
  have h3w : 3 * (∑ r : Fin d → Bool, w r) ≤ 4 * 2 ^ d := by
    rw [hsum_w]; omega
  have hpow : 3 ^ m * (∑ r : Fin d → Bool, w r) ^ m ≤ 4 ^ m * 2 ^ (m * d) := by
    calc 3 ^ m * (∑ r : Fin d → Bool, w r) ^ m
        = (3 * ∑ r : Fin d → Bool, w r) ^ m := by rw [← mul_pow]
      _ ≤ (4 * 2 ^ d) ^ m := 𝓑                   h3w m
      _ = 4 ^ m * 2 ^ (m * d) := by rw [mul_pow, ← pow_mul, 𝓶            d m]
  have hsum_pi : (∑ r : Fin d → Bool, w r) ^ m =
      ∑ f : Fin m → (Fin d → Bool), ∏ i : Fin m, w (f i) :=
    (sum_prod_pi w m).symm
  have hbad_le : Bad.card * 2 ^ (K + 1) ≤
      ∑ f : Fin m → (Fin d → Bool), ∏ i : Fin m, w (f i) := by
    have hterm : ∀ f ∈ Bad, 2 ^ (K + 1) ≤ ∏ i : Fin m, w (f i) := by
      intro f hf
      simp only [Bad, 𝓧                , 𝓗              , true_and] at hf
      have hprod : (∏ i : Fin m, w (f i)) =
          2 ^ (𝒶.filter           fun i => b (f i) = true).card := by
        simpa [w] using prod_ite_two_one 𝒶           (fun i => b (f i) = true)
      rw [hprod]
      exact Nat.pow_le_pow_right (by decide) hf
    calc Bad.card * 2 ^ (K + 1)
        = ∑ _f ∈ Bad, 2 ^ (K + 1) := by simp
      _ ≤ ∑ f ∈ Bad, ∏ i : Fin m, w (f i) := 𝓼                 hterm
      _ ≤ ∑ f : Fin m → (Fin d → Bool), ∏ i : Fin m, w (f i) :=
          𝓻                                (fun _ => 𝓷           _)
  have hmain1 : 3 ^ m * (Bad.card * 2 ^ (K + 1)) ≤ 4 ^ m * 2 ^ (m * d) := by
    calc 3 ^ m * (Bad.card * 2 ^ (K + 1))
        ≤ 3 ^ m * ∑ f : Fin m → (Fin d → Bool), ∏ i : Fin m, w (f i) :=
          𝓒                   _ hbad_le
      _ = 3 ^ m * (∑ r : Fin d → Bool, w r) ^ m := by rw [hsum_pi]
      _ ≤ 4 ^ m * 2 ^ (m * d) := hpow
  have h3pow : 3 ^ m = 3 * 9 ^ K := by
    dsimp only [m]
    exact pow_three_odd K
  have h4pow : 4 ^ m = (2 * 8 ^ K) * 2 ^ (K + 1) := by
    dsimp only [m]
    exact pow_four_odd K
  have hcancel : 3 * 9 ^ K * Bad.card ≤ 2 * 8 ^ K * 2 ^ (m * d) := by
    rw [h3pow, h4pow] at hmain1
    have hpos : 0 < 2 ^ (K + 1) := by positivity
    have hrearr : (3 * 9 ^ K * Bad.card) * 2 ^ (K + 1) ≤
        (2 * 8 ^ K * 2 ^ (m * d)) * 2 ^ (K + 1) := by
      calc (3 * 9 ^ K * Bad.card) * 2 ^ (K + 1)
          = (3 * 9 ^ K) * (Bad.card * 2 ^ (K + 1)) := by ring
        _ ≤ ((2 * 8 ^ K) * 2 ^ (K + 1)) * 2 ^ (m * d) := hmain1
        _ = (2 * 8 ^ K * 2 ^ (m * d)) * 2 ^ (K + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hrearr hpos
  have hexp : 2 ^ (n + 2) * 8 ^ K ≤ 9 ^ K := by
    dsimp [K]
    rw [pow_mul, pow_mul, ← mul_pow]
    exact 𝓑                   (by norm_num) (n + 2)
  have hfin : (3 * 9 ^ K) * (2 ^ (n + 2) * Bad.card) ≤ (3 * 9 ^ K) * 2 ^ (m * d) := by
    calc (3 * 9 ^ K) * (2 ^ (n + 2) * Bad.card)
        = 2 ^ (n + 2) * (3 * 9 ^ K * Bad.card) := by ring
      _ ≤ 2 ^ (n + 2) * (2 * 8 ^ K * 2 ^ (m * d)) := 𝓒                   _ hcancel
      _ = 2 * (2 ^ (n + 2) * 8 ^ K) * 2 ^ (m * d) := by ring
      _ ≤ 2 * 9 ^ K * 2 ^ (m * d) := by gcongr
      _ ≤ (3 * 9 ^ K) * 2 ^ (m * d) := by gcongr; norm_num
  exact Nat.le_of_mul_le_mul_left hfin (by positivity)

private def R_amp (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool) :
    (List Bool × List Bool) → Bool :=
  fun (x, w) =>
    let d := p.eval x.length
    let m := 12 * x.length + 25
    decide (6 * x.length + 13 ≤ countBlocks x d R m w)

private lemma amplified_prob_bound (L : DecisionProblem) (p : Polynomial ℕ)
    (R : (List Bool × List Bool) → Bool)
    (hacc : ∀ x : List Bool, (2 : ℚ) / 3 ≤
      ((𝒶.filter           fun r : Fin (p.eval x.length) → Bool =>
        R (x, 𝓁         r) = L x).card : ℚ) / 2 ^ p.eval x.length) :
    let p' := (𝒯            12 * 𝒸            + 𝒯            25) * p
    ∀ x : List Bool,
      (2 ^ (x.length + 2) - 1) * 2 ^ p'.eval x.length ≤
        2 ^ (x.length + 2) *
          (𝒶.filter           fun r : Fin (p'.eval x.length) → Bool =>
            R_amp p R (x, 𝓁         r) = L x).card := by
  intro p' x
  set n := x.length
  set d := p.eval n
  set m := 12 * n + 25
  have hp' : p'.eval n = m * d := by
    simp only [p', 𝓇                  , 𝓀                  , 𝓈                , 𝓉                ,
      d, m, n]
  rw [hp']
  let b : (Fin d → Bool) → Bool := fun r => decide (R (x, 𝓁         r) ≠ L x)
  have hB : 3 * (𝒶.filter           fun r : Fin d → Bool => b r = true).card ≤ 2 ^ d := by
    set G := (𝒶.filter           fun r : Fin d → Bool => R (x, 𝓁         r) = L x).card
    set B := (𝒶.filter           fun r : Fin d → Bool => b r = true).card
    have hGB : G + B = 2 ^ d := by
      have hpred : (𝒶.filter           fun r : Fin d → Bool => b r = true) =
          𝒶.filter           (fun r : Fin d → Bool => ¬ (R (x, 𝓁         r) = L x)) := by
        ext r; simp [b]
      dsimp only [G, B]
      rw [hpred, 𝓊                                     ]
      simp [𝓓                ]
    have hx := hacc x
    have hpow_pos : (0 : ℚ) < (2 ^ d : ℕ) := by positivity
    have hx' : (2 : ℚ) / 3 ≤ (G : ℚ) / ((2 ^ d : ℕ) : ℚ) := by
      simpa [G, d, n] using hx
    have hq : (2 : ℚ) * ((2 ^ d : ℕ) : ℚ) ≤ 3 * (G : ℚ) := by
      have h1 := (le_div_iff₀ hpow_pos).mp hx'
      linarith
    have hnat : 2 * 2 ^ d ≤ 3 * G := by exact_mod_cast hq
    omega
  have hbad := amp_bad_bound n d b hB
  let Bad := 𝒶.filter           fun f : Fin m → (Fin d → Bool) =>
    6 * n + 13 ≤ (𝒶.filter           fun i => b (f i) = true).card
  let Bad' := 𝒶.filter           fun r : Fin (m * d) → Bool =>
    R_amp p R (x, 𝓁         r) ≠ L x
  let Good' := 𝒶.filter           fun r : Fin (m * d) → Bool =>
    R_amp p R (x, 𝓁         r) = L x
  have hcard_eq : Bad'.card = Bad.card := by
    refine 𝔃                 (splitFinEquiv m d) ?_
    intro r
    simp only [Bad', Bad, 𝓧                , 𝓗              , true_and]
    have hcnt : countBlocks x d R m (𝓁         r) =
        (𝒶.filter           fun i : Fin m =>
          R (x, 𝓁         (splitFinEquiv m d r i)) = true).card := by
      rw [countBlocks_ofFn, 𝓥                 ]
      rfl
    have hRamp : R_amp p R (x, 𝓁         r) =
        decide (6 * n + 13 ≤ (𝒶.filter           fun i : Fin m =>
          R (x, 𝓁         (splitFinEquiv m d r i)) = true).card) := by
      simp only [R_amp, hcnt, n, d, m]
    rw [hRamp]
    cases hLx : L x
    · have hb_eq : (𝒶.filter           fun i : Fin m => b (splitFinEquiv m d r i) = true) =
          𝒶.filter           (fun i : Fin m =>
            R (x, 𝓁         (splitFinEquiv m d r i)) = true) := by
        ext i; simp [b, hLx]
      rw [hb_eq]
      simp
    · have hsum : (𝒶.filter           fun i : Fin m =>
            R (x, 𝓁         (splitFinEquiv m d r i)) = true).card +
          (𝒶.filter           fun i : Fin m => b (splitFinEquiv m d r i) = true).card = m := by
        have hb_not : (𝒶.filter           fun i : Fin m => b (splitFinEquiv m d r i) = true) =
            𝒶.filter           (fun i : Fin m =>
              ¬ (R (x, 𝓁         (splitFinEquiv m d r i)) = true)) := by
          ext i; simp [b, hLx]
        rw [hb_not, 𝓊                                     ]
        simp
      simp only [ne_eq, decide_eq_true_eq, not_le, m] at hsum ⊢
      omega
  have hGB' : Good'.card + Bad'.card = 2 ^ (m * d) := by
    have hpred : Bad' = 𝒶.filter           (fun r : Fin (m * d) → Bool =>
        ¬ (R_amp p R (x, 𝓁         r) = L x)) := by
      ext r; simp [Bad']
    dsimp only [Good']
    rw [hpred, 𝓊                                     ]
    simp [𝓓                ]
  have hBad'_le : 2 ^ (n + 2) * Bad'.card ≤ 2 ^ (m * d) := by
    rw [hcard_eq]; exact hbad
  have hmul_sum : 2 ^ (n + 2) * Good'.card + 2 ^ (n + 2) * Bad'.card = 2 ^ (n + 2) * 2 ^ (m * d) := by
    rw [← Nat.mul_add, hGB']
  have hsub : (2 ^ (n + 2) - 1) * 2 ^ (m * d) = 2 ^ (n + 2) * 2 ^ (m * d) - 2 ^ (m * d) := by
    rw [Nat.sub_mul, one_mul]
  change (2 ^ (n + 2) - 1) * 2 ^ (m * d) ≤ 2 ^ (n + 2) * Good'.card
  rw [hsub]
  omega

end AmplificationMath

section AmplificationTM2

private theorem tm2_prepPairLen :
    Nonempty (TM2ComputableInPolyTime
      (pairEnc bitEncode bitEncode)
      (pairEnc (pairEnc bitEncode bitEncode) unaryEnc)
      (fun p : List Bool × List Bool => (p, p.1.length))) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 4
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v == some true)
                (.pop 0 (fun _ o => o)
                  (.pop 0 (fun _ o => o)
                    (.pop 0 (fun _ o => o)
                      (.pop 0 (fun v _ => v)
                        (.pop 0 (fun v _ => v)
                          (.push 1 (fun _ => true)
                            (.push 1 (fun _ => true)
                              (.push 1 (fun _ => true)
                                (.push 1 (fun v => v.getD false)
                                  (.push 1 (fun _ => true)
                                    (.push 1 (fun _ => false)
                                      (.push 2 (fun _ => true)
                                        (.load (fun _ => none) (.goto fun _ => 0))))))))))))))
                (.push 1 (fun _ => false)
                  (.load (fun _ => none) (.goto fun _ => 1))))
        | 1 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 1 (fun v => v.getD false)
                  (.load (fun _ => none) (.goto fun _ => 1)))
                (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 =>
            .pop 2 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 0 (fun _ => true)
                  (.load (fun _ => none) (.goto fun _ => 2)))
                (.push 0 (fun _ => false)
                  (.load (fun _ => none) (.goto fun _ => 3))))
        | 3 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 0 (fun v => v.getD false)
                  (.push 0 (fun _ => true)
                    (.load (fun _ => none) (.goto fun _ => 3))))
                (.load (fun _ => none) .halt)) }
  have hp0 : ∀ (x rest acc : List Bool) (k : ℕ),
      EvalsToInTime tm.step
        ⟨some 0, none, mkH3 (delimit (bitEncode x) ++ rest) acc (𝒜              k true)⟩
        (some ⟨some 1, none,
          mkH3 rest ((delimit (bitEncode x)).reverse ++ acc) (𝒜              (x.length + k) true)⟩)
        (x.length + 1) := by
    intro x
    induction x with
    | nil =>
        intro rest acc k
        have hstep : tm.step
            ⟨some 0, none, mkH3 (delimit (bitEncode ([] : List Bool)) ++ rest) acc (𝒜              k true)⟩ =
            some ⟨some 1, none, mkH3 rest (false :: acc) (𝒜              k true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, bitEncode_listBool_nil, delimit,
            𝒴               , 𝒰              , mkH3, 𝒞              , 𝒢             ,
            update_mkH3_0, update_mkH3_1]
          rfl
        simp only [bitEncode_listBool_nil, delimit, 𝓔                , 𝒷               ,
          𝒰              , 𝒴               , 𝒻              , 𝓂           ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b x ih =>
        intro rest acc k
        have hstep : tm.step
            ⟨some 0, none, mkH3 (delimit (bitEncode (b :: x)) ++ rest) acc (𝒜              k true)⟩ =
            some ⟨some 0, none,
              mkH3 (delimit (bitEncode x) ++ rest)
                (false :: true :: b :: true :: true :: true :: acc)
                (𝒜              (k + 1) true)⟩ := by
          rw [delimit_bitEncode_cons]
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, 𝒴               , mkH3,
            𝒞              , 𝒢             , beq_self_eq_true, cond_true, 𝒱               ,
            update_mkH3_0, update_mkH3_1, update_mkH3_2, 𝒲                  ]
          rfl
        have hrest := ih rest (false :: true :: b :: true :: true :: true :: acc) (k + 1)
        have hrev : (delimit (bitEncode x)).reverse ++
            (false :: true :: b :: true :: true :: true :: acc) =
            (delimit (bitEncode (b :: x))).reverse ++ acc := by
          rw [delimit_bitEncode_cons]; simp
        have hadd : x.length + (k + 1) = (b :: x).length + k := by simp; omega
        rw [hrev, hadd] at hrest
        exact evalsToInTime_step hstep hrest
  have hp1 : ∀ (ws acc s2 : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH3 ws acc s2⟩
        (some ⟨some 2, none, mkH3 [] (ws.reverse ++ acc) s2⟩)
        (ws.length + 1) := by
    intro ws
    induction ws with
    | nil =>
        intro acc s2
        have hstep : tm.step ⟨some 1, none, mkH3 [] acc s2⟩ =
            some ⟨some 2, none, mkH3 [] acc s2⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒪             , 𝒬            ,
            𝒩                 , cond_false, update_mkH3_0]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b ws ih =>
        intro acc s2
        have hstep : tm.step ⟨some 1, none, mkH3 (b :: ws) acc s2⟩ =
            some ⟨some 1, none, mkH3 ws (b :: acc) s2⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒞              , 𝒢             ,
            𝒥                 , cond_true, 𝒱               , update_mkH3_0, update_mkH3_1]
          rfl
        have hrest := ih (b :: acc) s2
        have hrev : ws.reverse ++ b :: acc = (b :: ws).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hp2 : ∀ (k m : ℕ) (s1 : List Bool),
      EvalsToInTime tm.step
        ⟨some 2, none, mkH3 (𝒜              m true) s1 (𝒜              k true)⟩
        (some ⟨some 3, none, mkH3 (delimit [] ++ 𝒜              (k + m) true) s1 []⟩)
        (k + 1) := by
    intro k
    induction k with
    | zero =>
        intro m s1
        have hstep : tm.step ⟨some 2, none, mkH3 (𝒜              m true) s1 []⟩ =
            some ⟨some 3, none, mkH3 (delimit [] ++ 𝒜              m true) s1 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒪             , 𝒬            ,
            𝒩                 , cond_false, update_mkH3_2, update_mkH3_0, delimit]
          rfl
        simp only [𝓂           ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro m s1
        have hstep : tm.step ⟨some 2, none, mkH3 (𝒜              m true) s1 (true :: 𝒜              k true)⟩ =
            some ⟨some 2, none, mkH3 (𝒜              (m + 1) true) s1 (𝒜              k true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒞              , 𝒢             ,
            𝒥                 , cond_true, update_mkH3_2, update_mkH3_0, 𝒲                  ]
          rfl
        have hrest := ih (m + 1) s1
        have hadd : k + (m + 1) = k + 1 + m := by omega
        rw [hadd] at hrest
        exact evalsToInTime_step hstep hrest
  have hp3 : ∀ (xs acc u : List Bool),
      EvalsToInTime tm.step
        ⟨some 3, none, mkH3 (delimit acc ++ u) xs []⟩
        (some ⟨none, none, mkH3 (delimit (xs.reverse ++ acc) ++ u) [] []⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc u
        have hstep : tm.step ⟨some 3, none, mkH3 (delimit acc ++ u) [] []⟩ =
            some ⟨none, none, mkH3 (delimit acc ++ u) [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒪             , 𝒬            ,
            𝒩                 , cond_false, update_mkH3_1]
          rfl
        simp only [𝒷               , 𝒰              , 𝒻              ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons c xs ih =>
        intro acc u
        have hstep : tm.step ⟨some 3, none, mkH3 (delimit acc ++ u) (c :: xs) []⟩ =
            some ⟨some 3, none, mkH3 (delimit (c :: acc) ++ u) xs []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒞              , 𝒢             ,
            𝒥                 , cond_true, 𝒱               , update_mkH3_1, update_mkH3_0, delimit]
          rfl
        have hrest := ih (c :: acc) u
        have hrev : xs.reverse ++ c :: acc = (c :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 𝒯            2 * 𝒸            + 𝒯            4
    outputsFun := fun p => by
      rcases p with ⟨x, w⟩
      let enc := pairEnc bitEncode bitEncode (x, w)
      have hinit : initList tm (𝒳        (Equiv.refl Bool).invFun enc) =
          ⟨some 0, none, mkH3 (delimit (bitEncode x) ++ bitEncode w) [] []⟩ := by
        change initList tm (𝒳        id enc) = _
        rw [𝓃          ]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (𝒳        (Equiv.refl Bool).invFun
          (pairEnc (pairEnc bitEncode bitEncode) unaryEnc ((x, w), x.length))) =
          ⟨none, none, mkH3 (delimit enc ++ unaryEnc x.length) [] []⟩ := by
        change haltList tm (𝒳        id _) = _
        rw [𝓃          ]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have h1 := hp0 x (bitEncode w) [] 0
      simp only [𝒵              , 𝓆           , 𝒹                  ] at h1
      have h2 := hp1 (bitEncode w) (delimit (bitEncode x)).reverse (𝒜              x.length true)
      have hrev_enc : (bitEncode w).reverse ++ (delimit (bitEncode x)).reverse = enc.reverse := by
        simp [enc, pairEnc]
      rw [hrev_enc] at h2
      have h3 := hp2 x.length 0 enc.reverse
      simp only [𝓆           , 𝒹                  ] at h3
      have h4 := hp3 enc.reverse [] (unaryEnc x.length)
      simp only [𝒾                   , 𝒵              , 𝒽                  ] at h4
      have hchain := (((h1.trans _ _ _ _ _ _ h2).trans _ _ _ _ _ _ h3).trans _ _ _ _ _ _ h4)
      rw [← hinit, ← hhalt] at hchain
      have hlen : enc.length = (delimit (bitEncode x)).length + (bitEncode w).length := by
        simp [enc, pairEnc]
      have hdx : (delimit (bitEncode x)).length = 6 * x.length + 1 := by
        simp [length_delimit, bitEncode_listBool_length]; omega
      have hbound :
          (enc.length + 1) + ((x.length + 1) + (((bitEncode w).length + 1) + (x.length + 1))) ≤
          (𝒯            2 * 𝒸            + 𝒯            4).eval enc.length := by
        simp only [𝓀                  , 𝓇                  , 𝓈                , 𝓉                ]
        omega
      exact evalsToInTime_mono hchain hbound }⟩

private def mkH8 (s0 s1 s2 s3 s4 s5 s6 s7 : List Bool) : ∀ _ : Fin 8, List Bool
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3
  | 4 => s4
  | 5 => s5
  | 6 => s6
  | 7 => s7

private lemma update_mkH8_0 (s0 s0' s1 s2 s3 s4 s5 s6 s7 : List Bool) :
    𝒦               (mkH8 s0 s1 s2 s3 s4 s5 s6 s7) 0 s0' = mkH8 s0' s1 s2 s3 s4 s5 s6 s7 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH8_1 (s0 s1 s1' s2 s3 s4 s5 s6 s7 : List Bool) :
    𝒦               (mkH8 s0 s1 s2 s3 s4 s5 s6 s7) 1 s1' = mkH8 s0 s1' s2 s3 s4 s5 s6 s7 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH8_2 (s0 s1 s2 s2' s3 s4 s5 s6 s7 : List Bool) :
    𝒦               (mkH8 s0 s1 s2 s3 s4 s5 s6 s7) 2 s2' = mkH8 s0 s1 s2' s3 s4 s5 s6 s7 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH8_3 (s0 s1 s2 s3 s3' s4 s5 s6 s7 : List Bool) :
    𝒦               (mkH8 s0 s1 s2 s3 s4 s5 s6 s7) 3 s3' = mkH8 s0 s1 s2 s3' s4 s5 s6 s7 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH8_4 (s0 s1 s2 s3 s4 s4' s5 s6 s7 : List Bool) :
    𝒦               (mkH8 s0 s1 s2 s3 s4 s5 s6 s7) 4 s4' = mkH8 s0 s1 s2 s3 s4' s5 s6 s7 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH8_5 (s0 s1 s2 s3 s4 s5 s5' s6 s7 : List Bool) :
    𝒦               (mkH8 s0 s1 s2 s3 s4 s5 s6 s7) 5 s5' = mkH8 s0 s1 s2 s3 s4 s5' s6 s7 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH8_6 (s0 s1 s2 s3 s4 s5 s6 s6' s7 : List Bool) :
    𝒦               (mkH8 s0 s1 s2 s3 s4 s5 s6 s7) 6 s6' = mkH8 s0 s1 s2 s3 s4 s5 s6' s7 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH8_7 (s0 s1 s2 s3 s4 s5 s6 s7 s7' : List Bool) :
    𝒦               (mkH8 s0 s1 s2 s3 s4 s5 s6 s7) 7 s7' = mkH8 s0 s1 s2 s3 s4 s5 s6 s7' := by
  funext k; fin_cases k <;> rfl

private theorem tm2_ampLoop
    (R : (List Bool × List Bool) → Bool)
    (hR : TM2ComputableInPolyTime (pairEnc bitEncode bitEncode) bitEncode R) :
    Nonempty (TM2ComputableInPolyTime
      (pairEnc (pairEnc bitEncode bitEncode) (pairEnc unaryEnc unaryEnc))
      bitEncode
      (fun p : (List Bool × List Bool) × (ℕ × ℕ) =>
        decide (p.2.2 < 2 * countBlocks p.1.1 p.2.1 R p.2.2 p.1.2))) := by
  let M := hR.tm
  have : Fintype M.K := M.kFin
  have : Fintype M.Λ := M.ΛFin
  have : Fintype M.σ := M.σFin
  let invR := hR.inputAlphabet.invFun
  let tm : FinTM2 :=
    { K := Fin 8 ⊕ M.K
      k₀ := .inl 0
      k₁ := .inl 0
      Γ := Sum.elim (fun _ : Fin 8 => Bool) M.Γ
      Λ := Fin 20 ⊕ M.Λ
      main := .inl 0
      σ := Option Bool × M.σ
      initialState := (none, M.initialState)
      Γk₀Fin := (inferInstance : Fintype Bool)
      m := fun
        | .inr l => embedStmt (Γ_H := fun _ : Fin 8 => Bool) (fun _ => (13 : Fin 20)) (M.m l)
        | .inl 0 =>
            .pop (.inl 0) (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.pop (.inl 0) (fun s o => (o, s.2))
                  (.push (.inl 5) (fun s => s.1.getD false)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl 0))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 1)))
        | .inl 1 =>
            .pop (.inl 0) (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.pop (.inl 0) (fun s o => (o, s.2))
                  (.push (.inl 3) (fun s => s.1.getD false)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl 1))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 2)))
        | .inl 2 =>
            .pop (.inl 0) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 4) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 2)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 3)))
        | .inl 3 =>
            .pop (.inl 5) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 0) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 3)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 4)))
        | .inl 4 =>
            .pop (.inl 0) (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.push (.inl 1) (fun _ => true)
                  (.pop (.inl 0) (fun s o => (o, s.2))
                    (.push (.inl 1) (fun s => s.1.getD false)
                      (.load (fun s => (none, s.2)) (.goto fun _ => .inl 4)))))
                (.push (.inl 1) (fun _ => false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 5))))
        | .inl 5 =>
            .pop (.inl 0) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.pop (.inl 0) (fun s o => (o, s.2))
                  (.pop (.inl 0) (fun s _ => s)
                    (.push (.inl 5) (fun s => s.1.getD false)
                      (.load (fun s => (none, s.2)) (.goto fun _ => .inl 5)))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 6)))
        | .inl 6 =>
            .pop (.inl 5) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 2) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 6)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 7)))
        | .inl 7 =>
            .pop (.inl 4) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 8))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 14)))
        | .inl 8 =>
            .pop (.inl 3) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 5) (fun _ => true)
                  (.pop (.inl 2) (fun s o => (o, s.2))
                    (.branch (fun s => s.1.isSome)
                      (.push (.inl 0) (fun s => s.1.getD false)
                        (.load (fun s => (none, s.2)) (.goto fun _ => .inl 8)))
                      (.load (fun s => (none, s.2)) (.goto fun _ => .inl 8)))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 9)))
        | .inl 9 =>
            .pop (.inl 5) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 3) (fun _ => true)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 9)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 10)))
        | .inl 10 =>
            .pop (.inl 0) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inr M.k₀) (fun _ => invR false)
                  (.push (.inr M.k₀) (fun s => invR (s.1.getD false))
                    (.push (.inr M.k₀) (fun _ => invR true)
                      (.load (fun s => (none, s.2)) (.goto fun _ => .inl 10)))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 11)))
        | .inl 11 =>
            .pop (.inl 1) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 5) (fun s => s.1.getD false)
                  (.push (.inr M.k₀) (fun s => invR (s.1.getD false))
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl 11))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 12)))
        | .inl 12 =>
            .pop (.inl 5) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 1) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 12)))
                (.load (fun _ => (none, M.initialState)) (.goto fun _ => .inr M.main)))
        | .inl 13 =>
            .pop (.inr M.k₁) (fun _ o => (o.map hR.outputAlphabet, M.initialState))
              (.branch (fun s => s.1 == some true)
                (.push (.inl 6) (fun _ => true)
                  (.load (fun _ => (none, M.initialState)) (.goto fun _ => .inl 7)))
                (.push (.inl 7) (fun _ => true)
                  (.load (fun _ => (none, M.initialState)) (.goto fun _ => .inl 7))))
        | .inl 14 =>
            .pop (.inl 1) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 14))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 15)))
        | .inl 15 =>
            .pop (.inl 2) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 15))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 16)))
        | .inl 16 =>
            .pop (.inl 3) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 16))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 17)))
        | .inl 17 =>
            .pop (.inl 6) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.pop (.inl 7) (fun s o => (o, s.2))
                  (.branch (fun s => s.1.isSome)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl 17))
                    (.push (.inl 0) (fun _ => true)
                      (.load (fun s => (none, s.2)) (.goto fun _ => .inl 18)))))
                (.push (.inl 0) (fun _ => false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 19))))
        | .inl 18 =>
            .pop (.inl 6) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 18))
                (.load (fun s => (none, s.2)) .halt))
        | .inl _ =>
            .pop (.inl 7) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 19))
                (.load (fun s => (none, s.2)) .halt)) }
  have hparseOuter : ∀ (u rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 0), (none, M.initialState),
          mkStk (mkH8 (delimit u ++ rest) [] [] [] [] acc [] []) (fun _ => [])⟩
        (some ⟨some (.inl 1), (none, M.initialState),
          mkStk (mkH8 rest [] [] [] [] (u.reverse ++ acc) [] []) (fun _ => [])⟩)
        (u.length + 1) := by
    intro u
    induction u with
    | nil =>
        intro rest acc
        have hstep : tm.step
            ⟨some (.inl 0), (none, M.initialState),
              mkStk (mkH8 (delimit [] ++ rest) [] [] [] [] acc [] []) (fun _ => [])⟩ =
            some ⟨some (.inl 1), (none, M.initialState),
              mkStk (mkH8 rest [] [] [] [] acc [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 0)) _ _) = _
          simp only [tm, TM2.stepAux, delimit, 𝒴               , 𝒰              , mkStk, mkH8, Sum.elim,
            𝒞              , 𝒢             ,
            show (some false == some true) = false from rfl, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_0]
        simp only [𝒷               , 𝒰              , 𝒻              ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b u ih =>
        intro rest acc
        have hstep : tm.step
            ⟨some (.inl 0), (none, M.initialState),
              mkStk (mkH8 (delimit (b :: u) ++ rest) [] [] [] [] acc [] []) (fun _ => [])⟩ =
            some ⟨some (.inl 0), (none, M.initialState),
              mkStk (mkH8 (delimit u ++ rest) [] [] [] [] (b :: acc) [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 0)) _ _) = _
          simp only [tm, TM2.stepAux, delimit, 𝒴               , mkStk, mkH8, Sum.elim,
            𝒞              , 𝒢             , beq_self_eq_true, cond_true]
          erw [update_mkStk_inl, update_mkH8_0]
          simp only [mkStk, mkH8, 𝒞              , 𝒢             , 𝒱               ]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_0, update_mkStk_inl, update_mkH8_5]; rfl
        have hrest := ih rest (b :: acc)
        have hrev : u.reverse ++ b :: acc = (b :: u).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hparseD : ∀ (u rest acc s5 : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 1), (none, M.initialState),
          mkStk (mkH8 (delimit u ++ rest) [] [] acc [] s5 [] []) (fun _ => [])⟩
        (some ⟨some (.inl 2), (none, M.initialState),
          mkStk (mkH8 rest [] [] (u.reverse ++ acc) [] s5 [] []) (fun _ => [])⟩)
        (u.length + 1) := by
    intro u
    induction u with
    | nil =>
        intro rest acc s5
        have hstep : tm.step
            ⟨some (.inl 1), (none, M.initialState),
              mkStk (mkH8 (delimit [] ++ rest) [] [] acc [] s5 [] []) (fun _ => [])⟩ =
            some ⟨some (.inl 2), (none, M.initialState),
              mkStk (mkH8 rest [] [] acc [] s5 [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 1)) _ _) = _
          simp only [tm, TM2.stepAux, delimit, 𝒴               , 𝒰              , mkStk, mkH8, Sum.elim,
            𝒞              , 𝒢             ,
            show (some false == some true) = false from rfl, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_0]
        simp only [𝒷               , 𝒰              , 𝒻              ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b u ih =>
        intro rest acc s5
        have hstep : tm.step
            ⟨some (.inl 1), (none, M.initialState),
              mkStk (mkH8 (delimit (b :: u) ++ rest) [] [] acc [] s5 [] []) (fun _ => [])⟩ =
            some ⟨some (.inl 1), (none, M.initialState),
              mkStk (mkH8 (delimit u ++ rest) [] [] (b :: acc) [] s5 [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 1)) _ _) = _
          simp only [tm, TM2.stepAux, delimit, 𝒴               , mkStk, mkH8, Sum.elim,
            𝒞              , 𝒢             , beq_self_eq_true, cond_true]
          erw [update_mkStk_inl, update_mkH8_0]
          simp only [mkStk, mkH8, 𝒞              , 𝒢             , 𝒱               ]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_0, update_mkStk_inl, update_mkH8_3]; rfl
        have hrest := ih rest (b :: acc) s5
        have hrev : u.reverse ++ b :: acc = (b :: u).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hmoveM : ∀ (ms s3 acc s5 : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 2), (none, M.initialState),
          mkStk (mkH8 ms [] [] s3 acc s5 [] []) (fun _ => [])⟩
        (some ⟨some (.inl 3), (none, M.initialState),
          mkStk (mkH8 [] [] [] s3 (ms.reverse ++ acc) s5 [] []) (fun _ => [])⟩)
        (ms.length + 1) := by
    intro ms
    induction ms with
    | nil =>
        intro s3 acc s5
        have hstep : tm.step
            ⟨some (.inl 2), (none, M.initialState),
              mkStk (mkH8 [] [] [] s3 acc s5 [] []) (fun _ => [])⟩ =
            some ⟨some (.inl 3), (none, M.initialState),
              mkStk (mkH8 [] [] [] s3 acc s5 [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 2)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_0]
        simp only [𝒷               , 𝒰              , 𝒻              ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b ms ih =>
        intro s3 acc s5
        have hstep : tm.step
            ⟨some (.inl 2), (none, M.initialState),
              mkStk (mkH8 (b :: ms) [] [] s3 acc s5 [] []) (fun _ => [])⟩ =
            some ⟨some (.inl 2), (none, M.initialState),
              mkStk (mkH8 ms [] [] s3 (b :: acc) s5 [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 2)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒞              , 𝒢             , 𝒥                 , cond_true, 𝒱               ]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_0, update_mkStk_inl, update_mkH8_4]; rfl
        have hrest := ih s3 (b :: acc) s5
        have hrev : ms.reverse ++ b :: acc = (b :: ms).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hrevXW : ∀ (xs acc s3 s4 : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 3), (none, M.initialState),
          mkStk (mkH8 acc [] [] s3 s4 xs [] []) (fun _ => [])⟩
        (some ⟨some (.inl 4), (none, M.initialState),
          mkStk (mkH8 (xs.reverse ++ acc) [] [] s3 s4 [] [] []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc s3 s4
        have hstep : tm.step
            ⟨some (.inl 3), (none, M.initialState),
              mkStk (mkH8 acc [] [] s3 s4 [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl 4), (none, M.initialState),
              mkStk (mkH8 acc [] [] s3 s4 [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 3)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_5]
        simp only [𝒷               , 𝒰              , 𝒻              ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro acc s3 s4
        have hstep : tm.step
            ⟨some (.inl 3), (none, M.initialState),
              mkStk (mkH8 acc [] [] s3 s4 (b :: xs) [] []) (fun _ => [])⟩ =
            some ⟨some (.inl 3), (none, M.initialState),
              mkStk (mkH8 (b :: acc) [] [] s3 s4 xs [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 3)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒞              , 𝒢             , 𝒥                 , cond_true, 𝒱               ]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_5, update_mkStk_inl, update_mkH8_0]; rfl
        have hrest := ih (b :: acc) s3 s4
        have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hparseDX : ∀ (u rest acc s3 s4 : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 4), (none, M.initialState),
          mkStk (mkH8 (delimit u ++ rest) acc [] s3 s4 [] [] []) (fun _ => [])⟩
        (some ⟨some (.inl 5), (none, M.initialState),
          mkStk (mkH8 rest ((delimit u).reverse ++ acc) [] s3 s4 [] [] []) (fun _ => [])⟩)
        (u.length + 1) := by
    intro u
    induction u with
    | nil =>
        intro rest acc s3 s4
        have hstep : tm.step
            ⟨some (.inl 4), (none, M.initialState),
              mkStk (mkH8 (delimit [] ++ rest) acc [] s3 s4 [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl 5), (none, M.initialState),
              mkStk (mkH8 rest (false :: acc) [] s3 s4 [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 4)) _ _) = _
          simp only [tm, TM2.stepAux, delimit, 𝒴               , 𝒰              , mkStk, mkH8, Sum.elim,
            𝒞              , 𝒢             ,
            show (some false == some true) = false from rfl, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_0, update_mkStk_inl, update_mkH8_1]; rfl
        simp only [delimit, 𝓔                , 𝒷               , 𝒰              , 𝒴               ,
          𝒻              ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b u ih =>
        intro rest acc s3 s4
        have hstep : tm.step
            ⟨some (.inl 4), (none, M.initialState),
              mkStk (mkH8 (delimit (b :: u) ++ rest) acc [] s3 s4 [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl 4), (none, M.initialState),
              mkStk (mkH8 (delimit u ++ rest) (b :: true :: acc) [] s3 s4 [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 4)) _ _) = _
          simp only [tm, TM2.stepAux, delimit, 𝒴               , mkStk, mkH8, Sum.elim,
            𝒞              , 𝒢             , beq_self_eq_true, cond_true]
          erw [update_mkStk_inl, update_mkH8_0, update_mkStk_inl, update_mkH8_1]
          simp only [mkStk, mkH8, 𝒞              , 𝒢             , 𝒱               ]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_0, update_mkStk_inl, update_mkH8_1]; rfl
        have hrest := ih rest (b :: true :: acc) s3 s4
        have hrev : (delimit u).reverse ++ b :: true :: acc = (delimit (b :: u)).reverse ++ acc := by
          simp [delimit]
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hdecW : ∀ (w s1 s3 s4 acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 5), (none, M.initialState),
          mkStk (mkH8 (bitEncode w) s1 [] s3 s4 acc [] []) (fun _ => [])⟩
        (some ⟨some (.inl 6), (none, M.initialState),
          mkStk (mkH8 [] s1 [] s3 s4 (w.reverse ++ acc) [] []) (fun _ => [])⟩)
        (w.length + 1) := by
    intro w
    induction w with
    | nil =>
        intro s1 s3 s4 acc
        have hstep : tm.step
            ⟨some (.inl 5), (none, M.initialState),
              mkStk (mkH8 (bitEncode ([] : List Bool)) s1 [] s3 s4 acc [] []) (fun _ => [])⟩ =
            some ⟨some (.inl 6), (none, M.initialState),
              mkStk (mkH8 [] s1 [] s3 s4 acc [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 5)) _ _) = _
          simp only [tm, TM2.stepAux, bitEncode_listBool_nil, mkStk, mkH8, Sum.elim,
            𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_0]
        simp only [𝒷               , 𝒰              , 𝒻              ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b w ih =>
        intro s1 s3 s4 acc
        have hstep : tm.step
            ⟨some (.inl 5), (none, M.initialState),
              mkStk (mkH8 (bitEncode (b :: w)) s1 [] s3 s4 acc [] []) (fun _ => [])⟩ =
            some ⟨some (.inl 5), (none, M.initialState),
              mkStk (mkH8 (bitEncode w) s1 [] s3 s4 (b :: acc) [] []) (fun _ => [])⟩ := by
          rw [bitEncode_listBool_cons]
          change some (TM2.stepAux (tm.m (.inl 5)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒞              , 𝒢             , 𝒥                 , cond_true]
          erw [update_mkStk_inl, update_mkH8_0]
          simp only [mkStk, mkH8, 𝒞              , 𝒢             ]
          erw [update_mkStk_inl, update_mkH8_0]
          simp only [mkStk, mkH8, 𝒢             , 𝒱               ]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_0, update_mkStk_inl, update_mkH8_5]; rfl
        have hrest := ih s1 s3 s4 (b :: acc)
        have hrev : w.reverse ++ b :: acc = (b :: w).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hrevW : ∀ (ws s1 acc s3 s4 : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 6), (none, M.initialState),
          mkStk (mkH8 [] s1 acc s3 s4 ws [] []) (fun _ => [])⟩
        (some ⟨some (.inl 7), (none, M.initialState),
          mkStk (mkH8 [] s1 (ws.reverse ++ acc) s3 s4 [] [] []) (fun _ => [])⟩)
        (ws.length + 1) := by
    intro ws
    induction ws with
    | nil =>
        intro s1 acc s3 s4
        have hstep : tm.step
            ⟨some (.inl 6), (none, M.initialState),
              mkStk (mkH8 [] s1 acc s3 s4 [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl 7), (none, M.initialState),
              mkStk (mkH8 [] s1 acc s3 s4 [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 6)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_5]
        simp only [𝒷               , 𝒰              , 𝒻              ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b ws ih =>
        intro s1 acc s3 s4
        have hstep : tm.step
            ⟨some (.inl 6), (none, M.initialState),
              mkStk (mkH8 [] s1 acc s3 s4 (b :: ws) [] []) (fun _ => [])⟩ =
            some ⟨some (.inl 6), (none, M.initialState),
              mkStk (mkH8 [] s1 (b :: acc) s3 s4 ws [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 6)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒞              , 𝒢             , 𝒥                 , cond_true, 𝒱               ]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_5, update_mkStk_inl, update_mkH8_2]; rfl
        have hrest := ih s1 (b :: acc) s3 s4
        have hrev : ws.reverse ++ b :: acc = (b :: ws).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have htakeBlock : ∀ (d : ℕ) (w dxR mS acc0 : List Bool) (acc5 : ℕ) (yS nS : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 8), (none, M.initialState),
          mkStk (mkH8 acc0 dxR w (𝒜              d true) mS (𝒜              acc5 true) yS nS) (fun _ => [])⟩
        (some ⟨some (.inl 9), (none, M.initialState),
          mkStk (mkH8 ((w.take d).reverse ++ acc0) dxR (w.drop d) [] mS
            (𝒜              (d + acc5) true) yS nS) (fun _ => [])⟩)
        (d + 1) := by
    intro d
    induction d with
    | zero =>
        intro w dxR mS acc0 acc5 yS nS
        have hstep : tm.step
            ⟨some (.inl 8), (none, M.initialState),
              mkStk (mkH8 acc0 dxR w [] mS (𝒜              acc5 true) yS nS) (fun _ => [])⟩ =
            some ⟨some (.inl 9), (none, M.initialState),
              mkStk (mkH8 acc0 dxR w [] mS (𝒜              acc5 true) yS nS) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 8)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_3]
        simp only [𝔄             , 𝒷               , 𝒰              , 𝓲             ,
          𝒹                  , 𝓂           ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ d ih =>
        intro w dxR mS acc0 acc5 yS nS
        cases w with
        | nil =>
            have hstep : tm.step
                ⟨some (.inl 8), (none, M.initialState),
                  mkStk (mkH8 acc0 dxR [] (true :: 𝒜              d true) mS
                    (𝒜              acc5 true) yS nS) (fun _ => [])⟩ =
                some ⟨some (.inl 8), (none, M.initialState),
                  mkStk (mkH8 acc0 dxR [] (𝒜              d true) mS
                    (𝒜              (acc5 + 1) true) yS nS) (fun _ => [])⟩ := by
              change some (TM2.stepAux (tm.m (.inl 8)) _ _) = _
              simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
                𝒞              , 𝒢             , 𝒥                 , cond_true]
              erw [update_mkStk_inl, update_mkH8_3, update_mkStk_inl, update_mkH8_5]
              simp only [mkStk, mkH8, 𝒪             , 𝒬            , 𝒩                 , cond_false,
                𝒲                  ]
              congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_2]
            have hrest := ih [] dxR mS acc0 (acc5 + 1) yS nS
            have hadd : d + (acc5 + 1) = d + 1 + acc5 := by omega
            rw [hadd] at hrest
            simp only [𝓳            , 𝓴            , 𝒷               , 𝒰              ] at hrest
            simp only [𝓳            , 𝓴            , 𝒷               , 𝒰              ,
              𝒲                  ]
            exact evalsToInTime_step hstep hrest
        | cons b w' =>
            have hstep : tm.step
                ⟨some (.inl 8), (none, M.initialState),
                  mkStk (mkH8 acc0 dxR (b :: w') (true :: 𝒜              d true) mS
                    (𝒜              acc5 true) yS nS) (fun _ => [])⟩ =
                some ⟨some (.inl 8), (none, M.initialState),
                  mkStk (mkH8 (b :: acc0) dxR w' (𝒜              d true) mS
                    (𝒜              (acc5 + 1) true) yS nS) (fun _ => [])⟩ := by
              change some (TM2.stepAux (tm.m (.inl 8)) _ _) = _
              simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
                𝒞              , 𝒢             , 𝒥                 , cond_true]
              erw [update_mkStk_inl, update_mkH8_3, update_mkStk_inl, update_mkH8_5]
              simp only [mkStk, mkH8, 𝒞              , 𝒢             , 𝒥                 , cond_true,
                𝒱               , 𝒲                  ]
              congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_2, update_mkStk_inl, update_mkH8_0]; rfl
            have hrest := ih w' dxR mS (b :: acc0) (acc5 + 1) yS nS
            have hrev : (w'.take d).reverse ++ b :: acc0 = ((b :: w').take (d + 1)).reverse ++ acc0 := by
              simp [𝔅                  ]
            have hadd : d + (acc5 + 1) = d + 1 + acc5 := by omega
            rw [hrev, hadd] at hrest
            simp only [𝔊                  , 𝒲                  ]
            exact evalsToInTime_step hstep hrest
  have hrestoreD : ∀ (d acc3 : ℕ) (io dxR w mS yS nS : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 9), (none, M.initialState),
          mkStk (mkH8 io dxR w (𝒜              acc3 true) mS (𝒜              d true) yS nS) (fun _ => [])⟩
        (some ⟨some (.inl 10), (none, M.initialState),
          mkStk (mkH8 io dxR w (𝒜              (d + acc3) true) mS [] yS nS) (fun _ => [])⟩)
        (d + 1) := by
    intro d
    induction d with
    | zero =>
        intro acc3 io dxR w mS yS nS
        have hstep : tm.step
            ⟨some (.inl 9), (none, M.initialState),
              mkStk (mkH8 io dxR w (𝒜              acc3 true) mS [] yS nS) (fun _ => [])⟩ =
            some ⟨some (.inl 10), (none, M.initialState),
              mkStk (mkH8 io dxR w (𝒜              acc3 true) mS [] yS nS) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 9)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_5]
        simp only [𝒹                  , 𝓂           ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ d ih =>
        intro acc3 io dxR w mS yS nS
        have hstep : tm.step
            ⟨some (.inl 9), (none, M.initialState),
              mkStk (mkH8 io dxR w (𝒜              acc3 true) mS (true :: 𝒜              d true) yS nS)
                (fun _ => [])⟩ =
            some ⟨some (.inl 9), (none, M.initialState),
              mkStk (mkH8 io dxR w (𝒜              (acc3 + 1) true) mS (𝒜              d true) yS nS)
                (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 9)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒞              , 𝒢             , 𝒥                 , cond_true, 𝒲                  ]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_5, update_mkStk_inl, update_mkH8_3]; rfl
        have hrest := ih (acc3 + 1) io dxR w mS yS nS
        have hadd : d + (acc3 + 1) = d + 1 + acc3 := by omega
        rw [hadd] at hrest
        simp only [𝒲                  ]
        exact evalsToInTime_step hstep hrest
  have hencBlock : ∀ (xs acc dxR w dS mS yS nS : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 10), (none, M.initialState),
          mkStk (mkH8 xs dxR w dS mS [] yS nS) (initList M ((bitEncode acc).map invR)).stk⟩
        (some ⟨some (.inl 11), (none, M.initialState),
          mkStk (mkH8 [] dxR w dS mS [] yS nS)
            (initList M ((bitEncode (xs.reverse ++ acc)).map invR)).stk⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc dxR w dS mS yS nS
        have hstep : tm.step
            ⟨some (.inl 10), (none, M.initialState),
              mkStk (mkH8 [] dxR w dS mS [] yS nS) (initList M ((bitEncode acc).map invR)).stk⟩ =
            some ⟨some (.inl 11), (none, M.initialState),
              mkStk (mkH8 [] dxR w dS mS [] yS nS) (initList M ((bitEncode acc).map invR)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl 10)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_0]
        simp only [𝒷               , 𝒰              , 𝒻              ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro acc dxR w dS mS yS nS
        have hstep : tm.step
            ⟨some (.inl 10), (none, M.initialState),
              mkStk (mkH8 (b :: xs) dxR w dS mS [] yS nS) (initList M ((bitEncode acc).map invR)).stk⟩ =
            some ⟨some (.inl 10), (none, M.initialState),
              mkStk (mkH8 xs dxR w dS mS [] yS nS)
                (initList M ((bitEncode (b :: acc)).map invR)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl 10)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒞              , 𝒢             , 𝒥                 , cond_true, 𝒱               ]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH8_0, update_mkStk_inr, update_mkStk_inr, update_mkStk_inr]
          dsimp only [mkStk]
          congr 1; funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList, bitEncode_listBool_cons]
          · simp [initList, hk]
        have hrest := ih (b :: acc) dxR w dS mS yS nS
        have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hcopyDX : ∀ (s dxAcc w dS mS yS nS mk : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 11), (none, M.initialState),
          mkStk (mkH8 [] s w dS mS dxAcc yS nS) (initList M (mk.map invR)).stk⟩
        (some ⟨some (.inl 12), (none, M.initialState),
          mkStk (mkH8 [] [] w dS mS (s.reverse ++ dxAcc) yS nS)
            (initList M ((s.reverse ++ mk).map invR)).stk⟩)
        (s.length + 1) := by
    intro s
    induction s with
    | nil =>
        intro dxAcc w dS mS yS nS mk
        have hstep : tm.step
            ⟨some (.inl 11), (none, M.initialState),
              mkStk (mkH8 [] [] w dS mS dxAcc yS nS) (initList M (mk.map invR)).stk⟩ =
            some ⟨some (.inl 12), (none, M.initialState),
              mkStk (mkH8 [] [] w dS mS dxAcc yS nS) (initList M (mk.map invR)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl 11)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_1]
        simp only [𝒷               , 𝒰              , 𝒻              ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s ih =>
        intro dxAcc w dS mS yS nS mk
        have hstep : tm.step
            ⟨some (.inl 11), (none, M.initialState),
              mkStk (mkH8 [] (b :: s) w dS mS dxAcc yS nS) (initList M (mk.map invR)).stk⟩ =
            some ⟨some (.inl 11), (none, M.initialState),
              mkStk (mkH8 [] s w dS mS (b :: dxAcc) yS nS)
                (initList M ((b :: mk).map invR)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl 11)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒞              , 𝒢             , 𝒥                 , cond_true, 𝒱               ]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH8_1, update_mkStk_inl, update_mkH8_5, update_mkStk_inr]
          dsimp only [mkStk]
          congr 1; funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih (b :: dxAcc) w dS mS yS nS (b :: mk)
        have hrev1 : s.reverse ++ b :: dxAcc = (b :: s).reverse ++ dxAcc := by simp
        have hrev2 : s.reverse ++ b :: mk = (b :: s).reverse ++ mk := by simp
        rw [hrev1, hrev2] at hrest
        exact evalsToInTime_step hstep hrest
  have hrestoreDX : ∀ (s acc1 w dS mS yS nS : List Bool) (S_M : ∀ k, List (M.Γ k)),
      EvalsToInTime tm.step
        ⟨some (.inl 12), (none, M.initialState),
          mkStk (mkH8 [] acc1 w dS mS s yS nS) S_M⟩
        (some ⟨some (.inr M.main), (none, M.initialState),
          mkStk (mkH8 [] (s.reverse ++ acc1) w dS mS [] yS nS) S_M⟩)
        (s.length + 1) := by
    intro s
    induction s with
    | nil =>
        intro acc1 w dS mS yS nS S_M
        have hstep : tm.step
            ⟨some (.inl 12), (none, M.initialState),
              mkStk (mkH8 [] acc1 w dS mS [] yS nS) S_M⟩ =
            some ⟨some (.inr M.main), (none, M.initialState),
              mkStk (mkH8 [] acc1 w dS mS [] yS nS) S_M⟩ := by
          change some (TM2.stepAux (tm.m (.inl 12)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_5]
        simp only [𝒷               , 𝒰              , 𝒻              ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s ih =>
        intro acc1 w dS mS yS nS S_M
        have hstep : tm.step
            ⟨some (.inl 12), (none, M.initialState),
              mkStk (mkH8 [] acc1 w dS mS (b :: s) yS nS) S_M⟩ =
            some ⟨some (.inl 12), (none, M.initialState),
              mkStk (mkH8 [] (b :: acc1) w dS mS s yS nS) S_M⟩ := by
          change some (TM2.stepAux (tm.m (.inl 12)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒞              , 𝒢             , 𝒥                 , cond_true, 𝒱               ]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_5, update_mkStk_inl, update_mkH8_1]; rfl
        have hrest := ih (b :: acc1) w dS mS yS nS S_M
        have hrev : s.reverse ++ b :: acc1 = (b :: s).reverse ++ acc1 := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hafterR : ∀ (b : Bool) (dxR w dS mS : List Bool) (y n : ℕ),
      EvalsToInTime tm.step
        ⟨some (.inl 13), (none, M.initialState),
          mkStk (mkH8 [] dxR w dS mS [] (𝒜              y true) (𝒜              n true))
            (haltList M (𝒳        hR.outputAlphabet.invFun [b])).stk⟩
        (some ⟨some (.inl 7), (none, M.initialState),
          mkStk (mkH8 [] dxR w dS mS []
            (𝒜              (y + if b = true then 1 else 0) true)
            (𝒜              (n + if b = false then 1 else 0) true)) (fun _ => [])⟩)
        1 := by
    intro b dxR w dS mS y n
    have hhd : (haltList M (𝒳        hR.outputAlphabet.invFun [b])).stk M.k₁ =
        [hR.outputAlphabet.invFun b] := by
      simp [haltList]
    have hclear : 𝒦              
        (haltList M (𝒳        hR.outputAlphabet.invFun [b])).stk M.k₁ [] = fun _ => [] := by
      funext k
      by_cases hk : k = M.k₁
      · subst hk; simp
      · simp [haltList, hk]
    cases b
    · have hstep : tm.step
          ⟨some (.inl 13), (none, M.initialState),
            mkStk (mkH8 [] dxR w dS mS [] (𝒜              y true) (𝒜              n true))
              (haltList M (𝒳        hR.outputAlphabet.invFun [false])).stk⟩ =
          some ⟨some (.inl 7), (none, M.initialState),
            mkStk (mkH8 [] dxR w dS mS [] (𝒜              y true) (𝒜              (n + 1) true))
              (fun _ => [])⟩ := by
        change some (TM2.stepAux (tm.m (.inl 13)) _ _) = _
        simp only [tm, TM2.stepAux, mkStk, Sum.elim]
        have hinv : hR.outputAlphabet (hR.outputAlphabet.invFun false) = false :=
          hR.outputAlphabet.right_inv false
        rw [hhd]
        simp only [𝒞              , 𝒢             , 𝓍              , hinv,
          show (some false == some true) = false from rfl, cond_false, 𝒲                  ]
        congr 1; congr 1
        erw [update_mkStk_inr, hclear, update_mkStk_inl, update_mkH8_7]; rfl
      simp only [Bool.false_eq_true, ↓reduceIte, 𝓆           ]
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    · have hstep : tm.step
          ⟨some (.inl 13), (none, M.initialState),
            mkStk (mkH8 [] dxR w dS mS [] (𝒜              y true) (𝒜              n true))
              (haltList M (𝒳        hR.outputAlphabet.invFun [true])).stk⟩ =
          some ⟨some (.inl 7), (none, M.initialState),
            mkStk (mkH8 [] dxR w dS mS [] (𝒜              (y + 1) true) (𝒜              n true))
              (fun _ => [])⟩ := by
        change some (TM2.stepAux (tm.m (.inl 13)) _ _) = _
        simp only [tm, TM2.stepAux, mkStk, Sum.elim]
        have hinv : hR.outputAlphabet (hR.outputAlphabet.invFun true) = true :=
          hR.outputAlphabet.right_inv true
        rw [hhd]
        simp only [𝒞              , 𝒢             , 𝓍              , hinv,
          beq_self_eq_true, cond_true, 𝒲                  ]
        congr 1; congr 1
        erw [update_mkStk_inr, hclear, update_mkStk_inl, update_mkH8_6]; rfl
      simp only [Bool.true_eq_false, ↓reduceIte, 𝓆           ]
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  have hdrainDX : ∀ (dxR w dS yS nS : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 14), (none, M.initialState),
          mkStk (mkH8 [] dxR w dS [] [] yS nS) (fun _ => [])⟩
        (some ⟨some (.inl 15), (none, M.initialState),
          mkStk (mkH8 [] [] w dS [] [] yS nS) (fun _ => [])⟩)
        (dxR.length + 1) := by
    intro dxR
    induction dxR with
    | nil =>
        intro w dS yS nS
        have hstep : tm.step
            ⟨some (.inl 14), (none, M.initialState),
              mkStk (mkH8 [] [] w dS [] [] yS nS) (fun _ => [])⟩ =
            some ⟨some (.inl 15), (none, M.initialState),
              mkStk (mkH8 [] [] w dS [] [] yS nS) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 14)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_1]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b dxR ih =>
        intro w dS yS nS
        have hstep : tm.step
            ⟨some (.inl 14), (none, M.initialState),
              mkStk (mkH8 [] (b :: dxR) w dS [] [] yS nS) (fun _ => [])⟩ =
            some ⟨some (.inl 14), (none, M.initialState),
              mkStk (mkH8 [] dxR w dS [] [] yS nS) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 14)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒞              , 𝒢             , 𝒥                 , cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_1]
        exact evalsToInTime_step hstep (ih w dS yS nS)
  have hdrainW : ∀ (w dS yS nS : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 15), (none, M.initialState),
          mkStk (mkH8 [] [] w dS [] [] yS nS) (fun _ => [])⟩
        (some ⟨some (.inl 16), (none, M.initialState),
          mkStk (mkH8 [] [] [] dS [] [] yS nS) (fun _ => [])⟩)
        (w.length + 1) := by
    intro w
    induction w with
    | nil =>
        intro dS yS nS
        have hstep : tm.step
            ⟨some (.inl 15), (none, M.initialState),
              mkStk (mkH8 [] [] [] dS [] [] yS nS) (fun _ => [])⟩ =
            some ⟨some (.inl 16), (none, M.initialState),
              mkStk (mkH8 [] [] [] dS [] [] yS nS) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 15)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_2]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b w ih =>
        intro dS yS nS
        have hstep : tm.step
            ⟨some (.inl 15), (none, M.initialState),
              mkStk (mkH8 [] [] (b :: w) dS [] [] yS nS) (fun _ => [])⟩ =
            some ⟨some (.inl 15), (none, M.initialState),
              mkStk (mkH8 [] [] w dS [] [] yS nS) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 15)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒞              , 𝒢             , 𝒥                 , cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_2]
        exact evalsToInTime_step hstep (ih dS yS nS)
  have hdrainD : ∀ (dS yS nS : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 16), (none, M.initialState),
          mkStk (mkH8 [] [] [] dS [] [] yS nS) (fun _ => [])⟩
        (some ⟨some (.inl 17), (none, M.initialState),
          mkStk (mkH8 [] [] [] [] [] [] yS nS) (fun _ => [])⟩)
        (dS.length + 1) := by
    intro dS
    induction dS with
    | nil =>
        intro yS nS
        have hstep : tm.step
            ⟨some (.inl 16), (none, M.initialState),
              mkStk (mkH8 [] [] [] [] [] [] yS nS) (fun _ => [])⟩ =
            some ⟨some (.inl 17), (none, M.initialState),
              mkStk (mkH8 [] [] [] [] [] [] yS nS) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 16)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_3]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b dS ih =>
        intro yS nS
        have hstep : tm.step
            ⟨some (.inl 16), (none, M.initialState),
              mkStk (mkH8 [] [] [] (b :: dS) [] [] yS nS) (fun _ => [])⟩ =
            some ⟨some (.inl 16), (none, M.initialState),
              mkStk (mkH8 [] [] [] dS [] [] yS nS) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 16)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒞              , 𝒢             , 𝒥                 , cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_3]
        exact evalsToInTime_step hstep (ih yS nS)
  have hdrainYes : ∀ (y : ℕ) (out : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 18), (none, M.initialState),
          mkStk (mkH8 out [] [] [] [] [] (𝒜              y true) []) (fun _ => [])⟩
        (some ⟨none, (none, M.initialState), mkStk (mkH8 out [] [] [] [] [] [] []) (fun _ => [])⟩)
        (y + 1) := by
    intro y
    induction y with
    | zero =>
        intro out
        have hstep : tm.step
            ⟨some (.inl 18), (none, M.initialState),
              mkStk (mkH8 out [] [] [] [] [] [] []) (fun _ => [])⟩ =
            some ⟨none, (none, M.initialState),
              mkStk (mkH8 out [] [] [] [] [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 18)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_6]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ y ih =>
        intro out
        have hstep : tm.step
            ⟨some (.inl 18), (none, M.initialState),
              mkStk (mkH8 out [] [] [] [] [] (true :: 𝒜              y true) []) (fun _ => [])⟩ =
            some ⟨some (.inl 18), (none, M.initialState),
              mkStk (mkH8 out [] [] [] [] [] (𝒜              y true) []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 18)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒞              , 𝒢             , 𝒥                 , cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_6]
        exact evalsToInTime_step hstep (ih out)
  have hdrainNo : ∀ (n : ℕ) (out : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 19), (none, M.initialState),
          mkStk (mkH8 out [] [] [] [] [] [] (𝒜              n true)) (fun _ => [])⟩
        (some ⟨none, (none, M.initialState), mkStk (mkH8 out [] [] [] [] [] [] []) (fun _ => [])⟩)
        (n + 1) := by
    intro n
    induction n with
    | zero =>
        intro out
        have hstep : tm.step
            ⟨some (.inl 19), (none, M.initialState),
              mkStk (mkH8 out [] [] [] [] [] [] []) (fun _ => [])⟩ =
            some ⟨none, (none, M.initialState),
              mkStk (mkH8 out [] [] [] [] [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 19)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_7]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ n ih =>
        intro out
        have hstep : tm.step
            ⟨some (.inl 19), (none, M.initialState),
              mkStk (mkH8 out [] [] [] [] [] [] (true :: 𝒜              n true)) (fun _ => [])⟩ =
            some ⟨some (.inl 19), (none, M.initialState),
              mkStk (mkH8 out [] [] [] [] [] [] (𝒜              n true)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 19)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒞              , 𝒢             , 𝒥                 , cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_7]
        exact evalsToInTime_step hstep (ih out)
  have hcompare : ∀ (y n : ℕ),
      EvalsToInTime tm.step
        ⟨some (.inl 17), (none, M.initialState),
          mkStk (mkH8 [] [] [] [] [] [] (𝒜              y true) (𝒜              n true)) (fun _ => [])⟩
        (some ⟨none, (none, M.initialState),
          mkStk (mkH8 [decide (n < y)] [] [] [] [] [] [] []) (fun _ => [])⟩)
        (y + n + 2) := by
    intro y
    induction y with
    | zero =>
        intro n
        have hstep : tm.step
            ⟨some (.inl 17), (none, M.initialState),
              mkStk (mkH8 [] [] [] [] [] [] [] (𝒜              n true)) (fun _ => [])⟩ =
            some ⟨some (.inl 19), (none, M.initialState),
              mkStk (mkH8 [false] [] [] [] [] [] [] (𝒜              n true)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 17)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_6, update_mkStk_inl, update_mkH8_0]; rfl
        have hchain := evalsToInTime_step hstep (hdrainNo n [false])
        simp only [𝓱              , decide_false]
        exact evalsToInTime_mono hchain (by omega)
    | succ y ih =>
        intro n
        cases n with
        | zero =>
            have hstep : tm.step
                ⟨some (.inl 17), (none, M.initialState),
                  mkStk (mkH8 [] [] [] [] [] [] (true :: 𝒜              y true) []) (fun _ => [])⟩ =
                some ⟨some (.inl 18), (none, M.initialState),
                  mkStk (mkH8 [true] [] [] [] [] [] (𝒜              y true) []) (fun _ => [])⟩ := by
              change some (TM2.stepAux (tm.m (.inl 17)) _ _) = _
              simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
                𝒞              , 𝒢             , 𝒥                 , cond_true]
              erw [update_mkStk_inl, update_mkH8_6]
              simp only [mkStk, mkH8, 𝒪             , 𝒬            , 𝒩                 , cond_false]
              congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_7, update_mkStk_inl, update_mkH8_0]; rfl
            have hchain := evalsToInTime_step hstep (hdrainYes y [true])
            simp only [Nat.zero_lt_succ, decide_true]
            exact evalsToInTime_mono hchain (by omega)
        | succ n =>
            have hstep : tm.step
                ⟨some (.inl 17), (none, M.initialState),
                  mkStk (mkH8 [] [] [] [] [] [] (true :: 𝒜              y true)
                    (true :: 𝒜              n true)) (fun _ => [])⟩ =
                some ⟨some (.inl 17), (none, M.initialState),
                  mkStk (mkH8 [] [] [] [] [] [] (𝒜              y true) (𝒜              n true))
                    (fun _ => [])⟩ := by
              change some (TM2.stepAux (tm.m (.inl 17)) _ _) = _
              simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
                𝒞              , 𝒢             , 𝒥                 , cond_true]
              erw [update_mkStk_inl, update_mkH8_6]
              simp only [mkStk, mkH8, 𝒞              , 𝒢             , 𝒥                 , cond_true]
              congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_7]
            have hchain := evalsToInTime_step hstep (ih n)
            have hdec : decide (n < y) = decide (n + 1 < y + 1) := by simp
            rw [hdec] at hchain
            exact evalsToInTime_mono hchain (by omega)
  have hloop : ∀ (x : List Bool) (d L_in : ℕ),
      let dx := delimit (bitEncode x)
      dx.length ≤ L_in →
      d ≤ L_in →
      ∀ (k : ℕ) (w : List Bool) (y n : ℕ),
        dx.length + 3 * w.length ≤ L_in →
        EvalsToInTime tm.step
          ⟨some (.inl 7), (none, M.initialState),
            mkStk (mkH8 [] dx.reverse w (𝒜              d true) (𝒜              k true) []
              (𝒜              y true) (𝒜              n true)) (fun _ => [])⟩
          (some ⟨some (.inl 14), (none, M.initialState),
            mkStk (mkH8 [] dx.reverse (w.drop (k * d)) (𝒜              d true) [] []
              (𝒜              (y + countBlocks x d R k w) true)
              (𝒜              (n + missBlocks x d R k w) true)) (fun _ => [])⟩)
          (k * (hR.time.eval L_in + 5 * L_in + 7) + 1) := by
    intro x d L_in dx hdx_le hd_le k
    induction k with
    | zero =>
        intro w y n hw_le
        have hstep : tm.step
            ⟨some (.inl 7), (none, M.initialState),
              mkStk (mkH8 [] dx.reverse w (𝒜              d true) [] []
                (𝒜              y true) (𝒜              n true)) (fun _ => [])⟩ =
            some ⟨some (.inl 14), (none, M.initialState),
              mkStk (mkH8 [] dx.reverse w (𝒜              d true) [] []
                (𝒜              y true) (𝒜              n true)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 7)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_4]
        simp only [𝓵           , 𝓲             , countBlocks, missBlocks, 𝓆           ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro w y n hw_le
        have hstep7 : tm.step
            ⟨some (.inl 7), (none, M.initialState),
              mkStk (mkH8 [] dx.reverse w (𝒜              d true) (true :: 𝒜              k true) []
                (𝒜              y true) (𝒜              n true)) (fun _ => [])⟩ =
            some ⟨some (.inl 8), (none, M.initialState),
              mkStk (mkH8 [] dx.reverse w (𝒜              d true) (𝒜              k true) []
                (𝒜              y true) (𝒜              n true)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 7)) _ _) = _
          simp only [tm, TM2.stepAux, mkStk, mkH8, Sum.elim,
            𝒞              , 𝒢             , 𝒥                 , cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, update_mkH8_4]
        have h8 := htakeBlock d w dx.reverse (𝒜              k true) [] 0
          (𝒜              y true) (𝒜              n true)
        simp only [𝒵              , 𝓆           , 𝒹                  ] at h8
        have h9 := hrestoreD d 0 (w.take d).reverse dx.reverse (w.drop d) (𝒜              k true)
          (𝒜              y true) (𝒜              n true)
        simp only [𝓆           , 𝒹                  ] at h9
        have hinit_nil : (initList M ([].map invR)).stk = fun _ => [] := by
          funext j; unfold initList; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have h10 := hencBlock (w.take d).reverse [] dx.reverse (w.drop d)
          (𝒜              d true) (𝒜              k true)
          (𝒜              y true) (𝒜              n true)
        rw [bitEncode_listBool_nil, hinit_nil, 𝒾                   , 𝒵              , 𝒽                  ] at h10
        have h11 := hcopyDX dx.reverse [] (w.drop d)
          (𝒜              d true) (𝒜              k true)
          (𝒜              y true) (𝒜              n true)
          (bitEncode (w.take d))
        simp only [𝒾                   , 𝒵              , 𝒽                  ] at h11
        have h12 := hrestoreDX dx [] (w.drop d)
          (𝒜              d true) (𝒜              k true)
          (𝒜              y true) (𝒜              n true)
          (initList M ((dx ++ bitEncode (w.take d)).map invR)).stk
        simp only [𝒵              ] at h12
        have hR_raw := hR.outputsFun (x, w.take d)
        have hpair_eq : pairEnc bitEncode bitEncode (x, w.take d) = dx ++ bitEncode (w.take d) := rfl
        have hR_run : EvalsToInTime tm.step
            ⟨some (.inr M.main), (none, M.initialState),
              mkStk (mkH8 [] dx.reverse (w.drop d) (𝒜              d true) (𝒜              k true) []
                (𝒜              y true) (𝒜              n true))
                (initList M ((dx ++ bitEncode (w.take d)).map invR)).stk⟩
            (some ⟨some (.inl 13), (none, M.initialState),
              mkStk (mkH8 [] dx.reverse (w.drop d) (𝒜              d true) (𝒜              k true) []
                (𝒜              y true) (𝒜              n true))
                (haltList M (𝒳        hR.outputAlphabet.invFun [R (x, w.take d)])).stk⟩)
            (hR.time.eval (dx ++ bitEncode (w.take d)).length) := by
          have hraw' := hR_raw
          change TM2OutputsInTime M ((pairEnc bitEncode bitEncode (x, w.take d)).map invR) _ _ at hraw'
          rw [hpair_eq] at hraw'
          exact ⟨⟨hraw'.steps,
            iterate_step_embed (Γ_H := fun _ : Fin 8 => Bool) (fun _ => (13 : Fin 20))
              tm.m (fun _ => rfl) (none : Option Bool)
              (mkH8 [] dx.reverse (w.drop d) (𝒜              d true) (𝒜              k true) []
                (𝒜              y true) (𝒜              n true))
              hraw'.steps M.main M.initialState M.initialState _ _ hraw'.evals_in_steps⟩,
            hraw'.steps_le_m⟩
        have hwtake_le : (w.take d).length ≤ w.length := by simp
        have hR_len_le : (dx ++ bitEncode (w.take d)).length ≤ L_in := by
          simp only [𝓨                 , bitEncode_listBool_length]
          omega
        have hR_time_le : hR.time.eval (dx ++ bitEncode (w.take d)).length ≤ hR.time.eval L_in :=
          poly_eval_mono hR.time hR_len_le
        have hR_run' := evalsToInTime_mono hR_run hR_time_le
        have h13 := hafterR (R (x, w.take d)) dx.reverse (w.drop d)
          (𝒜              d true) (𝒜              k true) y n
        have hwdrop_le : dx.length + 3 * (w.drop d).length ≤ L_in := by
          have : (w.drop d).length ≤ w.length := by simp
          omega
        have hrest := ih (w.drop d)
          (y + if R (x, w.take d) = true then 1 else 0)
          (n + if R (x, w.take d) = false then 1 else 0)
          hwdrop_le
        have hdrop_eq : (w.drop d).drop (k * d) = w.drop ((k + 1) * d) := by
          rw [𝔍             , 𝓌           , 𝓖           ]
        have hy_eq : (y + if R (x, w.take d) = true then 1 else 0) +
            countBlocks x d R k (w.drop d) = y + countBlocks x d R (k + 1) w := by
          simp only [countBlocks]; omega
        have hn_eq : (n + if R (x, w.take d) = false then 1 else 0) +
            missBlocks x d R k (w.drop d) = n + missBlocks x d R (k + 1) w := by
          simp only [missBlocks]; omega
        rw [hdrop_eq, hy_eq, hn_eq] at hrest
        have hchain := evalsToInTime_step hstep7
          (((((((h8.trans _ _ _ _ _ _ h9).trans _ _ _ _ _ _ h10).trans _ _ _ _ _ _ h11).trans
            _ _ _ _ _ _ h12).trans _ _ _ _ _ _ hR_run').trans _ _ _ _ _ _ h13).trans
            _ _ _ _ _ _ hrest)
        have hwtake_d : (w.take d).length ≤ d := by simp
        have hstep_bound :
            k * (hR.time.eval L_in + 5 * L_in + 7) + 1 +
              (1 + (hR.time.eval L_in +
                (dx.length + 1 + (dx.length + 1 + ((w.take d).length + 1 +
                  (d + 1 + (d + 1))))))) + 1 ≤
            (k + 1) * (hR.time.eval L_in + 5 * L_in + 7) + 1 := by
          have hmul : (k + 1) * (hR.time.eval L_in + 5 * L_in + 7) =
              k * (hR.time.eval L_in + 5 * L_in + 7) + (hR.time.eval L_in + 5 * L_in + 7) := by
            ring
          omega
        exact evalsToInTime_mono hchain hstep_bound
  let T : Polynomial ℕ :=
    𝒸            * (hR.time + 𝒯            5 * 𝒸            + 𝒯            7) +
      𝒯            12 * 𝒸            + 𝒯            14
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun p => by
      rcases p with ⟨⟨x, w⟩, ⟨d, m⟩⟩
      let dx := delimit (bitEncode x)
      let xw := dx ++ bitEncode w
      let dm := delimit (unaryEnc d) ++ unaryEnc m
      let L_in := (pairEnc (pairEnc bitEncode bitEncode) (pairEnc unaryEnc unaryEnc) ((x, w), (d, m))).length
      have hL_in : L_in = 2 * xw.length + 1 + (2 * d + 1 + m) := by
        simp [L_in, pairEnc, xw, dx, unaryEnc, length_delimit]
      have hinit : initList tm (𝒳        (Equiv.refl Bool).invFun
          (pairEnc (pairEnc bitEncode bitEncode) (pairEnc unaryEnc unaryEnc) ((x, w), (d, m)))) =
          ⟨some (.inl 0), (none, M.initialState),
            mkStk (mkH8 (delimit xw ++ dm) [] [] [] [] [] [] []) (fun _ => [])⟩ := by
        change initList tm (𝒳        id _) = _
        erw [𝓃          ]; unfold initList; congr 1; funext k
        rcases k with k | k
        · fin_cases k <;> (simp [tm, mkStk, mkH8, pairEnc, xw, dx, dm]; try rfl)
        · rfl
      let hits := countBlocks x d R m w
      let misses := missBlocks x d R m w
      have hhm : hits + misses = m := countBlocks_add_missBlocks x d R m w
      have hdec_eq : decide (misses < hits) = decide (m < 2 * hits) := by
        have hiff : misses < hits ↔ m < 2 * hits := by omega
        exact decide_eq_decide.mpr hiff
      have hhalt : haltList tm (𝒳        (Equiv.refl Bool).invFun
          (bitEncode (decide (m < 2 * hits)))) =
          ⟨none, (none, M.initialState),
            mkStk (mkH8 [decide (misses < hits)] [] [] [] [] [] [] []) (fun _ => [])⟩ := by
        rw [← hdec_eq]
        change haltList tm (𝒳        id _) = _
        erw [𝓃          ]; unfold haltList; congr 1; funext k
        rcases k with k | k
        · fin_cases k <;> rfl
        · rfl
      have h1 := hparseOuter xw dm []
      simp only [𝒵              ] at h1
      have h2 := hparseD (unaryEnc d) (unaryEnc m) [] xw.reverse
      simp only [unaryEnc, 𝓜                     , 𝒵              , 𝓏                    ] at h2
      have h3 := hmoveM (𝒜              m true) (𝒜              d true) [] xw.reverse
      simp only [𝓜                     , 𝒵              , 𝓏                    ] at h3
      have h4 := hrevXW xw.reverse [] (𝒜              d true) (𝒜              m true)
      simp only [𝒾                   , 𝒵              , 𝒽                  ] at h4
      have h5 := hparseDX (bitEncode x) (bitEncode w) []
        (𝒜              d true) (𝒜              m true)
      simp only [𝒵              ] at h5
      have h6 := hdecW w dx.reverse (𝒜              d true) (𝒜              m true) []
      simp only [𝒵              ] at h6
      have h7 := hrevW w.reverse dx.reverse [] (𝒜              d true) (𝒜              m true)
      simp only [𝒾                   , 𝒵              , 𝒽                  ] at h7
      have hdx_le : dx.length ≤ L_in := by
        have : dx.length ≤ xw.length := by simp [xw]
        omega
      have hd_le : d ≤ L_in := by omega
      have hxw_le : dx.length + 3 * w.length ≤ L_in := by
        have : xw.length = dx.length + 3 * w.length := by
          simp [xw, bitEncode_listBool_length]
        omega
      have h8 := hloop x d L_in hdx_le hd_le m w 0 0 hxw_le
      simp only [𝓂           , 𝒹                  ] at h8
      have h9 := hdrainDX dx.reverse (w.drop (m * d)) (𝒜              d true)
        (𝒜              hits true) (𝒜              misses true)
      have h10 := hdrainW (w.drop (m * d)) (𝒜              d true)
        (𝒜              hits true) (𝒜              misses true)
      have h11 := hdrainD (𝒜              d true)
        (𝒜              hits true) (𝒜              misses true)
      have h12 := hcompare hits misses
      have hchain := ((((((((((h1.trans _ _ _ _ _ _ h2).trans _ _ _ _ _ _ h3).trans
        _ _ _ _ _ _ h4).trans _ _ _ _ _ _ h5).trans _ _ _ _ _ _ h6).trans
        _ _ _ _ _ _ h7).trans _ _ _ _ _ _ h8).trans _ _ _ _ _ _ h9).trans
        _ _ _ _ _ _ h10).trans _ _ _ _ _ _ h11).trans _ _ _ _ _ _ h12
      rw [← hinit, ← hhalt] at hchain
      have hbx_le : (bitEncode x).length ≤ L_in := by
        have : (bitEncode x).length ≤ dx.length := by simp [dx, length_delimit]; omega
        omega
      have hw_le : w.length ≤ L_in := by omega
      have hwdrop_le : (w.drop (m * d)).length ≤ L_in := by
        have : (w.drop (m * d)).length ≤ w.length := by simp
        omega
      have hm_le : m ≤ L_in := by omega
      have hmul_le : m * (hR.time.eval L_in + 5 * L_in + 7) ≤
          L_in * (hR.time.eval L_in + 5 * L_in + 7) :=
        𝓦                    _ hm_le
      have hbound :
          hits + misses + 2 +
            ((𝒜              d true).length + 1 +
              ((w.drop (m * d)).length + 1 +
                (dx.reverse.length + 1 +
                  (m * (hR.time.eval L_in + 5 * L_in + 7) + 1 +
                    (w.length + 1 +
                      (w.length + 1 +
                        ((bitEncode x).length + 1 +
                          (xw.length + 1 + (m + 1 + (d + 1 + (xw.length + 1))))))))))) ≤
            T.eval L_in := by
        simp only [𝒽                  , 𝓏                    , T, 𝓀                  ,
          𝓇                  , 𝓈                , 𝓉                ]
        omega
      exact evalsToInTime_mono hchain hbound }⟩

private theorem R_amp_isPolyTime (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool)
    (hR : IsPolyTime R) : IsPolyTime (R_amp p R) := by
  obtain ⟨hRm⟩ := hR
  have h1 := tm2_prepPairLen
  have h_dm : Nonempty (TM2ComputableInPolyTime unaryEnc (pairEnc unaryEnc unaryEnc)
      (fun n : ℕ => (p.eval n, 12 * n + 25))) := by
    let qm : Polynomial ℕ := 𝒯            12 * 𝒸            + 𝒯            25
    have hp1 := tm2_comp_nonempty unary_dup (tm2_mapSnd_nonempty (eα := unaryEnc) (unary_eval_poly p))
    have hp2 := tm2_comp_nonempty hp1 unary_swap
    have hp3 := tm2_comp_nonempty hp2 (tm2_mapSnd_nonempty (eα := unaryEnc) (unary_eval_poly qm))
    have hfun_dm : (Prod.map id qm.eval ∘ (Prod.swap ∘ (Prod.map id p.eval ∘ (fun n : ℕ => (n, n))))) =
        (fun n : ℕ => (p.eval n, 12 * n + 25)) := by
      funext n
      simp [𝓣                , Prod.map, qm]
    rw [← hfun_dm]
    exact hp3
  have h2 := tm2_comp_nonempty h1 (tm2_mapSnd_nonempty (eα := pairEnc bitEncode bitEncode) h_dm)
  have h3 := tm2_comp_nonempty h2 (tm2_ampLoop R hRm)
  have hfun : ((fun p_1 : (List Bool × List Bool) × (ℕ × ℕ) =>
        decide (p_1.2.2 < 2 * countBlocks p_1.1.1 p_1.2.1 R p_1.2.2 p_1.1.2)) ∘
      (Prod.map id (fun n : ℕ => (p.eval n, 12 * n + 25)) ∘
        (fun q : List Bool × List Bool => (q, q.1.length)))) =
      R_amp p R := by
    funext ⟨x, w⟩
    simp only [𝓣                , Prod.map, id_eq, R_amp]
    exact decide_eq_decide.mpr (by omega)
  change Nonempty (TM2ComputableInPolyTime (pairEnc bitEncode bitEncode) bitEncode (R_amp p R))
  rw [← hfun]
  exact h3

end AmplificationTM2

section MainProof

private theorem main_proof : OMA.R_ComplexityTheory_P_eq_BPP_R5.H1 := by
  intro hAmp
  refine Set.Subset.antisymm p_subset_bpp ?_
  intro L hL
  obtain ⟨p, R, hR, hacc⟩ := hL
  refine hAmp L ?_
  refine ⟨(𝒯            12 * 𝒸            + 𝒯            25) * p, R_amp p R,
    R_amp_isPolyTime p R hR, amplified_prob_bound L p R hacc⟩

end MainProof

end OMA.PEqBPPR5H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R5.H1 :=
  OMA.PEqBPPR5H1.main_proof
