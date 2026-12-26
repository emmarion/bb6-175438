From L3 Require lin3e137_cnt lin3e221_loop lin3e228_loop lin3e255_base lin3e257_jump lin3e257_measured lin3e258_scale lin3e259_block lin3e263_age lin3e263_period lin3e263_rule lin3e263_scheme lin3e264_layout lin3e264_step lin3e268_profile lin3e270_complete lin3e273_local lin3e277_rows lin3e283_request lin3e284_period lin3e287_level lin3e287_test lin3e288_table lin3e289_level lin3e289_lower lin3e294_gate lin3e295_cost lin3e295_lift lin3e295_tower lin3e38_k2 lin3e38_up lin3e41_fin lin3e41_tow.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e277_rows lin3e41_tow lin3e259_block lin3e263_scheme lin3e264_layout lin3e268_profile lin3e263_age.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e137_cnt lin3e228_loop lin3e264_step lin3e273_local lin3e255_base lin3e263_rule lin3e41_fin lin3e38_k2 lin3e257_measured lin3e270_complete lin3e221_loop lin3e258_scale lin3e289_level lin3e289_lower lin3e284_period lin3e283_request lin3e288_table lin3e287_test lin3e294_gate lin3e263_period lin3e287_level lin3e257_jump lin3e295_lift lin3e295_tower lin3e295_cost.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque buildAt payable lin3e227_relay.balanceAt last_counter timed cntA TInv.
Theorem entry_prices n irr l Rt v x u y a j w A b Q top c m look i :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let D:=table_at ka v x u y a j w in let ds:=layout d f p b Q in
 let mode:=established A 1 b in let r:=currentR ka A Q in
 let z:=output ka v x u y a j w A b m 0 Q top i in let final:=currentR ka A (Q+i) in
 let h:=summit (S m) D mode Q r i in
 extraCount b Q=m -> Q+i+1=16*b+cycle_length m ->
 synced (S m) (delayed A b m 0) Q i -> uniform (S m) D ->
 2<=A -> window ka (indexAt A Q) (waitingAt A Q) (i+look) ->
 2*pairsAt A Q<=N -> compactInv n N l Rt d f p A b Q top c ->
 lower_sizes (S m) D mode Q r i -> payable (D (S m)) h z -> lin3e277_rows.last_test (D (S m)) h z ->
 cost ka v x u y a j w A b m 0 Q top i /\
 edge_test (S m) D mode (Q+i) final z /\
 last_counter (S m) D mode (Q+i) final=h.
Proof.
 intros ka N d f p D ds mode r z final h C Date Y G B0 Win L H Lower Pay Last.
 assert (K0:3<=ka) by (unfold ka,level;lia).
 assert (E:D 0::row_tail (S m) D=ds).
 { unfold ds,layout,D,table_at. rewrite profile_tail,C. reflexivity. }
 assert (Z:extra ds d mode (Q+i)=[d]).
 { assert (Eq:Q+i=firstTime (length (d::f::map p (seq 0 (extraCount b Q)))) b).
   { cbn [length]. rewrite map_length,seq_length,C. unfold firstTime,cycle_length in *. lia. }
   unfold ds,layout. rewrite Eq. exact (proj1 (first_growth d f _ d A b)). }
 pose proof (level_profile (S n) irr Q A b a j w v x u y L) as T.
 cbv zeta in T. replace (S n+3) with ka in T by (unfold ka,level;lia).
 change (TowD ds) in T.
 set (ss:=buildAt ds mode Q r top).
 change (timed ds ss mode Q top /\
    TowerAt n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt ds ss c) in H.
 destruct H as (X & B & Al & _).
 rewrite <-E in T,X,B,Z.
 destruct ss as [|s t];[contradiction|].
 assert (K:fixedClass (D 0)) by exact (hres2_K ka ltac:(unfold ka,level;lia)).
 assert (F:Firstd d r (rsOf s)) by exact (proj2 Al).
 split;[exact (summit_cost (S m) D mode Q r i top s t T K B F X G Y Lower Pay)|].
 destruct (summit_correct (S m) D mode Q r i top s t d T K B F X G Y Z Lower) as [Fits Same].
 assert (Eq:final=affineAt (D 0) r i).
 { refine (initial_feed ka v A Q look (S i) K0 B0 _ i (le_n _)).
   replace (S i-1) with i by lia. exact Win. }
 rewrite Eq. split;[|exact Same]. unfold edge_test. rewrite Same. exact (conj Fits (conj Pay Last)).
Qed.
