From L3 Require lin3e40_w4 lin3e41_fin lin3e41_tow lin3e566_law lin3e570_row lin3e647_price lin3e653_find lin3e653_start lin3e695_turn lin3e729_ready lin3e729_row lin3e768_choose lin3e9_inv.
From Coq Require Import String List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e570_row lin3e566_law lin3e9_inv lin3e41_fin lin3e40_w4 lin3e647_price lin3e653_find lin3e653_start lin3e695_turn lin3e729_row lin3e729_ready.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e634_seed.next_input lin3e729_inner.beforeTwo.
From L3 Require Import lin3e566_law.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque horizonY horizonX rowPrice lin3e227_upper.tollL.
From L3 Require Import lin3e768_choose lin3e9_inv.
Local Open Scope nat_scope.
Definition excessPrice k := rowPrice (d4K k 0 0 0) (thirdValue k 0) (horizonY k).
Local Transparent rowPrice.
Lemma mark_price d r u : markedFrom d r u ->
 (rowPrice d r u mod mZ (dh d)=dc d)%Z.
Proof. intro H. unfold rowPrice. exact (H u _ (le_n _) (le_n _)). Qed.
Local Opaque rowPrice.
Lemma limit_mark d r i u m :
 readyRow d r i u m -> priceStop d r m u -> u<m ->
 (0<=rowPrice d r u /\ rowPrice d r u mod mZ (dh d)=dc d)%Z.
Proof.
 intros OK Stop J. destruct (OK J) as (_ & _ & (_ & _ & Low & _) & _ & _ & Dig).
 split;[destruct (proj1 (proj2 Stop));lia|exact (mark_price _ _ _ Dig)].
Qed.
Lemma excess_mark k :
 7<=k -> extra k=true ->
 (0<=excessPrice k /\ excessPrice k mod mZ (k+9)=c4h k)%Z.
Proof.
 intros K E. unfold extra,missing in E. cbv zeta in E.
 rewrite !Bool.andb_true_iff,Nat.ltb_lt in E. destruct E as [[J _] _].
 assert (H:dh (d4K k 0 0 0)=k+9) by reflexivity.
 assert (C:dc (d4K k 0 0 0)=c4h k) by reflexivity.
 unfold excessPrice. rewrite <-H,<-C.
 exact (limit_mark _ _ _ _ _ (ready_third k _ _ K (computed_second k K) (computed_third k K))
    (limit_spec _ _ _) J).
Qed.
