From L3 Require lin3e221_loop lin3e228_loop lin3e255_tick lin3e257_gate lin3e257_jump lin3e257_measured lin3e258_forecast lin3e263_rule lin3e273_local lin3e283_scheme lin3e287_orbit lin3e288_class lin3e288_lifts lin3e313_peel lin3e317_one lin3e374_dates lin3e38_k2 lin3e390_span lin3e41_tow lin3e441_again.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e273_local lin3e258_forecast lin3e228_loop lin3e255_tick lin3e221_loop lin3e283_scheme lin3e257_measured lin3e263_rule lin3e313_peel lin3e288_lifts lin3e317_one lin3e38_k2 lin3e287_orbit lin3e257_jump.
From Coq Require Import String.
From L3 Require Import lin3e288_class lin3e441_again lin3e374_dates lin3e390_span.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt remB affineAt scaleR.
Lemma four_inputs ka irr A Q v :
 let d:=lowD ka v in
 3<=ka -> 2<=A -> window ka (indexB irr A Q) (waitB irr A Q) 6 ->
 remB ka irr A (Q+1)=scaleR d (remB ka irr A Q) /\
 remB ka irr A (Q+1+3)=affineAt d (scaleR d (remB ka irr A Q)) 3.
Proof.
 intros d K B W.
 pose proof (origin_feed ka irr A Q 5 v 2 K B W) as H.
 pose proof (root_ok ka (ka+5) (ka+6) v K) as D.
 pose proof (H 1 ltac:(lia)) as X. pose proof (H 4 ltac:(lia)) as Y.
 unfold feedB in X,Y. unfold d. rewrite affine_next_i,affine_zero in X by exact D.
 split;[exact X|].
 replace (Q+1+3) with (Q+4) by lia. rewrite Y.
 rewrite !affine_next_i, !affine_zero by exact D. reflexivity.
Qed.
Local Opaque next_cash carry_top jumpR forecast scheduled rows_at TInv payable.
Theorem resend n irr l Rt v e ds A z Q top c :
 let ka:=level n in let d:=lowD ka v in let r:=remB ka irr A Q in
 let rows:=d::e::ds in let x:=remB ka irr A (Q+1+3) in
 2<=A -> window ka (indexB irr A Q) (waitB irr A Q) 6 ->
 TowD rows -> regular d -> lin3e288_lifts.gates d ->
 fullAt Q=true -> due_here d z Q r -> due_here d z (Q+1+3) x ->
 DatedBoth n irr l Rt rows A z Q top c ->
 let next:=snd (jumpR d (remB ka irr A (Q+1)) (carry_top d z Q r) 3) in
 payable d x next /\ forecast d x next=scaleR e (next_cash d z Q r).
Proof.
 intros ka d r rows x B W D R G F Due Last [S T].
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (four_inputs ka irr A Q v K B W) as [Step Price].
 fold d r in Step. fold d r x in Price. rewrite Step.
 fold ka r in S,T. pose proof (schedule_length _ _ _ _ _ S) as L.
 destruct (rows_at rows z Q r top) as [|s [|st t]];try discriminate L.
 exact (after_send d e ds s st t r z Q top x D (hres2_K ka K)
   (proj1 T) (proj2 (proj1 (proj2 T))) S R G F Due Price Last).
Qed.
