From L3 Require lin3e228_loop lin3e255_tick lin3e257_forget lin3e257_jump lin3e257_measured lin3e259_block lin3e268_profile lin3e285_index lin3e285_recover lin3e287_feed lin3e287_test lin3e41_fin lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e255_tick lin3e257_forget.
Import ListNotations.
From L3 Require Import lin3e259_block lin3e228_loop lin3e268_profile lin3e257_measured lin3e285_index lin3e257_jump lin3e287_feed lin3e287_test lin3e285_recover.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition profile (d f:ldat) (p:nat->ldat) i :=
 match i with 0=>d | 1=>f | S (S j)=>p j end.
Lemma mapped_tail m D p k :
 (forall i,D (S i)=p (k+i)) ->
 row_tail m D=map p (seq k m).
Proof.
 revert D k. induction m as [|m IH];intros D k E;[reflexivity|].
 cbn [row_tail seq map]. rewrite E,Nat.add_0_r. f_equal.
 apply IH. intro i. rewrite E. rewrite Nat.add_succ_r. reflexivity.
Qed.
Lemma profile_tail m d f p : row_tail (S m) (profile d f p)=f::map p (seq 0 m).
Proof.
 cbn [row_tail]. f_equal. apply mapped_tail. intro i. reflexivity.
Qed.
Lemma initial_feed ka w A Q look q :
 3<=ka -> 2<=A -> window ka (indexAt A Q) (waitingAt A Q) (q-1+look) ->
 affine_feed q (lowD ka w) (currentR ka A Q) (feed ka A Q).
Proof.
 intros K B W i L. unfold feed.
 rewrite <-(balance_index (lowD ka w) _ (stub 0 0) i
    (proj1 (proj2 (root_ok ka (ka+5) (ka+6) w K)))).
 symmetry. exact (proj2 (phase_run ka w A Q _ i K B W ltac:(lia) (stub 0 0))).
Qed.
Definition table_at ka v x u y a j w :=
 profile (lowD ka v) (d3K ka x u y) (higher ka a j w).
Local Opaque higher lin3e284_flow.fields lin3e227_relay.balanceAt lin3e284_flow.charges history payable_at TowD lin3e34_tr.First lin3e258_scale.fixedClass affine_feed TInv lin3e257_budget.betweenD lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e137_cnt.cntA.
