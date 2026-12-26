From BusyCoq Require TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e255_tick lin3e257_measured lin3e258_scale lin3e259_block lin3e263_age lin3e263_live lin3e263_scheme lin3e264_layout lin3e264_step lin3e268_profile lin3e270_complete lin3e277_relay lin3e277_rows lin3e277_timed lin3e38_k2 lin3e38_up lin3e41_fin lin3e41_tow lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e263_scheme lin3e263_age lin3e258_scale lin3e277_rows lin3e277_timed lin3e221_loop lin3e255_tick lin3e259_block lin3e263_live lin3e38_k2 lin3e277_relay lin3e264_step lin3e264_layout lin3e268_profile lin3e270_complete lin3e257_measured lin3e137_cnt lin3e41_fin.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition live_stopped n N l Rt ds A h skip Q top dst :=
 let mode:=established A h skip in
 let ss:=buildAt ds mode Q (currentR (level n) A Q) top in
 tower_stop (level n) N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt ds ss dst.
Local Opaque buildAt stop_checks timed TInv lin3e227_relay.balanceAt tower_stop.
Theorem live_stop n N l Rt a b w tail A h skip Q top c :
 let ka:=level n in let ds:=root ka a b w::tail in let mode:=established A h skip in
 TowD ds -> stop_checks ds mode Q (currentR ka A Q) top ->
 LiveInv n N l Rt ds A h skip Q top c ->
 exists dst, c -[tm]->+ dst /\ live_stopped n N l Rt ds A h skip Q top dst.
Proof.
 intros ka ds mode D B H.
 assert (K:fixedClass (root ka a b w)) by exact (hres2_K ka ltac:(unfold ka,level;lia)).
 unfold LiveInv in H. unfold live_stopped. fold ka mode in H |- *.
 set (ss:=buildAt ds mode Q (currentR ka A Q) top) in *.
 destruct H as (X & T & Al & R).
 destruct ss as [|s t];[contradiction|].
 assert (F:Firstd (root ka a b w) (currentR ka A Q) (rsOf s)) by exact (proj2 Al).
 pose proof (timed_stop (root ka a b w) tail mode Q _ _ s t D K T F X B) as Run.
 exact (relay_stop n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q)
    l Rt (root ka a b w) tail s t c eq_refl Run R).
Qed.
Definition stop_turn ka d f p A b Q top :=
 stop_checks (layout d f p b Q) (established A 1 b) Q (currentR ka A Q) top.
Definition stopped_turn n N l Rt d f p A b Q top :=
 live_stopped n N l Rt (layout d f p b Q) A 1 b Q top.
Theorem level_stop n irr l Rt v x u y a j w A b Q top c :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 2*pairsAt A Q<=N -> stop_turn ka d f p A b Q top ->
 compactInv n N l Rt d f p A b Q top c ->
 exists dst, c -[tm]->+ dst /\ stopped_turn n N l Rt d f p A b Q top dst.
Proof.
 intros ka N d f p H B T.
 pose proof (level_profile (S n) irr Q A b a j w v x u y H) as D.
 cbv zeta in D. replace (S n+3) with ka in D by (unfold ka,level;lia).
 exact (live_stop n N l Rt (ka+5) (ka+6) v
    (f::map p (seq 0 (extraCount b Q))) A 1 b Q top c D B T).
Qed.
