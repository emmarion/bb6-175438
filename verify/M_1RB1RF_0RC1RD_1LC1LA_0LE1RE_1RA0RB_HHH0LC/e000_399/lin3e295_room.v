From L3 Require lin3e137_cnt lin3e221_loop lin3e228_loop lin3e255_base lin3e257_counts lin3e257_measured lin3e258_forecast lin3e259_block lin3e259_index lin3e259_linked lin3e259_shape lin3e263_age lin3e263_scheme lin3e264_layout lin3e264_step lin3e268_profile lin3e270_complete lin3e284_period lin3e287_level lin3e290_capacity lin3e290_middle lin3e295_lift lin3e38_k2 lin3e38_up lin3e41_fin lin3e41_tow.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e258_forecast lin3e41_tow lin3e259_block lin3e263_scheme lin3e264_layout lin3e268_profile lin3e263_age.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e137_cnt lin3e228_loop lin3e264_step lin3e259_index lin3e255_base lin3e41_fin lin3e259_linked lin3e257_counts lin3e38_k2 lin3e257_measured lin3e259_shape lin3e270_complete lin3e221_loop lin3e284_period lin3e287_level lin3e290_middle lin3e290_capacity lin3e295_lift.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma last_quarter Q b m i :
 clockAt Q=0 -> Q+i+1=16*b+cycle_length m -> S i/4=S (i/4).
Proof.
 unfold clockAt,cycle_length. intros C E. rewrite Nat.pow_succ_r' in E.
 pose proof (Nat.div_mod Q 4 ltac:(lia)).
 pose proof (Nat.div_mod i 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound i 4 ltac:(lia)).
 assert (Eq:S i=S (i/4)*4) by lia. rewrite Eq,Nat.div_mul by lia. reflexivity.
Qed.
Definition above_two m (D:nat->ldat) mode Q r i :=
 let u:=prior_income (D 0) mode Q r in let hi:=older mode in let T:=upperTime mode Q in
 match m with
 | 0=>True
 | S k=>lower_sizes k (fun j=>D (S (S j))) (older hi) (upperTime hi T)
       (prior_income (D 1) hi T u) (i/4/4)
 end.
Local Opaque buildAt lin3e273_local.payable lin3e227_relay.balanceAt cntA TInv lin3e290_peak.fits_at lin3e259_origin.incoming higher.
Lemma lower_room n irr l Rt v x u y a j w A b Q top c m look i :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let D:=table_at ka v x u y a j w in let ds:=layout d f p b Q in
 let mode:=established A 1 b in let r:=currentR ka A Q in
 Q+i+1=16*b+cycle_length m -> clockAt Q=0 -> 2<=A -> 2<=look ->
 window ka (indexAt A Q) (waitingAt A Q) (i+look) ->
 2*pairsAt A Q<=N -> compactInv n N l Rt d f p A b Q top c ->
 headroom A Q (S i) look -> above_two m D mode Q r i ->
 lower_sizes (S m) D mode Q r i.
Proof.
 intros ka N d f p D ds mode r Date Clock B0 J Win L H Room High.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (V:window ka (indexAt A Q) (waitingAt A Q) (S i-1+look))
   by (replace (S i-1) with i by lia;exact Win).
 split;[exact (bottom_bound ka v A Q b (S i) look K B0 J (proj1 Room) V)|].
 destruct m as [|m];[exact I|]. split;[|exact High].
 pose proof (level_profile (S n) irr Q A b a j w v x u y L) as T.
 cbv zeta in T. replace (S n+3) with ka in T by (unfold ka,level;lia).
 change (TowD ds) in T.
 set (ss:=buildAt ds mode Q r top).
 change (timed ds ss mode Q top /\
    TowerAt n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt ds ss c) in H.
 destruct H as (X & B & Al & _).
 destruct ss as [|s t];[contradiction|]. destruct X as [Y X]. destruct t as [|z t];[contradiction|].
 assert (F:Firstd d r (rsOf s)) by exact (proj2 Al).
 destruct (link_exists _ _ _ _ _ _ (proj1 (proj2 T)) B) as (u0 & Init).
 pose proof (proj2 (linked_summary _ _ _ _ _ (proj1 T) (hres2_K ka K) (proj1 Init) F)) as E.
 destruct (proj2 Y) as [P M]. rewrite brief_phase in P. rewrite marker_brief in M.
 rewrite P,M,Clock in E.
 change (prior_income (D 0) mode Q r=u0) in E.
 rewrite E.
 pose proof (middle_bound ka v x u y A Q b (S i) look s u0 K (proj1 B) F
    (proj1 Init) Y Clock V Room) as Mid.
 rewrite (last_quarter Q b (S m) i Clock Date) in Mid.
 replace (upperTime mode Q) with (Q/4) by (unfold upperTime,mode;cbn [omitted];lia).
 exact Mid.
Qed.
