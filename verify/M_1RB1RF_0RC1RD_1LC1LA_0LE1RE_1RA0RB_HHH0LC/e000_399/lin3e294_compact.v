From L3 Require lin3e137_cnt lin3e20_zone lin3e221_loop lin3e255_base lin3e257_measured lin3e258_scale lin3e259_block lin3e263_age lin3e263_period lin3e263_rule lin3e263_scheme lin3e264_layout lin3e264_step lin3e268_profile lin3e270_complete lin3e277_live lin3e279_rows lin3e284_period lin3e287_level lin3e287_test lin3e288_table lin3e293_unwind lin3e294_gate lin3e294_result lin3e38_k2 lin3e38_up lin3e41_fin lin3e41_tow.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e277_live lin3e41_tow lin3e259_block lin3e263_scheme lin3e264_layout lin3e268_profile lin3e263_age.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e279_rows lin3e137_cnt lin3e264_step lin3e20_zone lin3e255_base lin3e263_rule lin3e41_fin lin3e38_k2 lin3e257_measured lin3e270_complete lin3e221_loop lin3e258_scale lin3e293_unwind lin3e284_period lin3e287_level lin3e288_table lin3e287_test lin3e294_gate lin3e263_period lin3e294_result.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque buildAt lin3e273_local.payable lin3e227_relay.balanceAt last_counter child_size timed cntA TInv.
Theorem compact_edge n irr l Rt v x u y a j w A b Q top c m span :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let D:=table_at ka v x u y a j w in let ds:=layout d f p b Q in
 let mode:=established A 1 b in let r:=currentR ka A Q in
 let test:=edge_test (S m) D mode Q r top in
 let answer:=finish (D (S m)) (last_counter (S m) D mode Q r) top span in
 extraCount b Q=m -> Q+1=16*b+cycle_length m -> uniform (S m) D ->
 2*pairsAt A Q<=N -> compactInv n N l Rt d f p A b Q top c ->
 child_size ds=S (Pnx (dP (D (S m)))) /\
 (stop_turn ka d f p A b Q top <-> test) /\
 (test -> receipt ds (buildAt ds mode Q r top) r span=answer).
Proof.
 intros ka N d f p D ds mode r test answer C Date G L H.
 assert (E:D 0::row_tail (S m) D=ds).
 { unfold ds,layout,D,table_at. rewrite profile_tail,C. reflexivity. }
 split;[rewrite <-E;apply last_size|].
 assert (Z:extra ds d mode Q=[d]).
 { assert (Eq:Q=firstTime (length (d::f::map p (seq 0 (extraCount b Q)))) b).
   { cbn [length]. rewrite map_length,seq_length,C. unfold firstTime,cycle_length in *. lia. }
   unfold ds,layout. rewrite Eq at 2. exact (proj1 (first_growth d f _ d A b)). }
 pose proof (level_profile (S n) irr Q A b a j w v x u y L) as T.
 cbv zeta in T. replace (S n+3) with ka in T by (unfold ka,level;lia).
 change (TowD ds) in T.
 set (ss:=buildAt ds mode Q r top).
 change (timed ds ss mode Q top /\
    TowerAt n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt ds ss c) in H.
 destruct H as (X & B & Al & _).
 unfold stop_turn. fold ds mode r ss.
 rewrite <-E in T,X,B,Z |- *.
 destruct ss as [|s t];[contradiction|].
 assert (K:fixedClass (D 0)) by exact (hres2_K ka ltac:(unfold ka,level;lia)).
 assert (F:Firstd d r (rsOf s)) by exact (proj2 Al).
 pose proof (edge_iff (S m) D mode Q r top s t d T K B F X G Z) as I0.
 split;[exact I0|]. intro M.
 exact (edge_result (S m) D mode Q r top s t span T K B F X (proj2 I0 M)).
Qed.
