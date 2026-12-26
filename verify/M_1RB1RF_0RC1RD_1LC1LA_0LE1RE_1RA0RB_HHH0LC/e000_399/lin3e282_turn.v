From BusyCoq Require TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e223_cycle lin3e228_loop lin3e255_base lin3e257_counts lin3e257_measured lin3e258_forecast lin3e259_block lin3e259_linked lin3e259_shape lin3e263_age lin3e263_live lin3e263_scheme lin3e263_tick lin3e264_layout lin3e264_step lin3e268_profile lin3e270_complete lin3e277_live lin3e277_rows lin3e279_law lin3e279_rows lin3e279_suffix lin3e280_walk lin3e281_clear lin3e282_funded lin3e282_live lin3e38_k2 lin3e38_up lin3e41_fin lin3e41_tow lin3r_rules.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e277_rows lin3e277_live lin3e258_forecast lin3e41_tow lin3e259_block lin3e263_scheme lin3e264_layout lin3e268_profile lin3e279_suffix lin3e263_age.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e279_rows lin3e137_cnt lin3e228_loop lin3e264_step lin3e255_base lin3e41_fin lin3e280_walk lin3e259_linked lin3e257_counts lin3e263_tick lin3e38_k2 lin3e223_cycle lin3e257_measured lin3e259_shape lin3e270_complete lin3e221_loop lin3e279_law lin3e263_live lin3e281_clear lin3e282_funded lin3e282_live.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque cntA lin3e9_unit.KR lin3e20_zone.Pnx lin3e273_local.payable forecast buildAt lin3e259_origin.recover lin3e227_relay.balanceAt.
Theorem turn_rejoin n irr l Rt w0 x u y a j w A b Q top span gap v c mid look :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka w0 in let f:=d3K ka x u y in let p:=higher ka a j w in
 2<=A -> train_room (child_size (layout d f p b Q)) span gap v ->
 window ka (indexAt A Q) (waitingAt A Q) look ->
 2*pairsAt A (Q+1)<=N -> stop_turn ka d f p A b Q top ->
 compactInv n N l Rt d f p A b Q top mid ->
 sent_turn n N l d f p A b Q top span gap v c ->
 let tower:=layout d f p b Q in
 exists token R dst, residue tower span v R /\ (2<=token)%N /\ c -[tm]->+ dst /\
   LiveInv n N l R tower A 1 b (Q+1) (empty_top top token) dst.
Proof.
 intros ka N d f p HA Tr W L B H S0 tower. unfold tower.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (J:2*pairsAt A Q<=N) by (clear - L;unfold pairsAt in *;lia).
 pose proof (level_profile (S n) irr Q A b a j w w0 x u y J) as D.
 cbv zeta in D. replace (S n+3) with ka in D by (unfold ka,level;lia).
 unfold compactInv,LiveInv in H. unfold sent_turn in S0. fold ka in S0 |- *.
 set (ds:=layout d f p b Q) in *.
 set (r:=currentR ka A Q) in *.
 set (ss:=buildAt ds (established A 1 b) Q r top) in *.
 change (timed ds ss (established A 1 b) Q top /\
    TowerAt n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt ds ss mid) in H.
 destruct H as (X & T & Al & R).
 unfold stop_turn in B. fold ds r in B.
 unfold ds,layout in D,B,X,T. fold ka d f p in D.
 destruct ss as [|s t];[contradiction|].
 pose proof X as Dates. pose proof B as Checks. destruct X as [C Y]. destruct t as [|z t];[contradiction|].
 assert (F:Firstd d r (rsOf s)) by exact (proj2 Al).
 destruct (link_exists _ _ _ _ _ _ (proj1 (proj2 D)) T) as (u0 & Init).
 pose proof (proj1 (linked_summary d f s u0 r (proj1 D) (hres2_K ka K) (proj1 Init) F)) as E.
 destruct (proj2 C) as [P M]. rewrite brief_phase in P. rewrite marker_brief in M.
 rewrite P,M in E. cbn [stop_checks valueAt] in B. rewrite E in B.
 destruct B as (Clock & Pay & _).
 destruct (full_form _ _ _ C Clock) as (rs & G & g & gf & ->).
 refine (rejoin n N l w0 f (map p (seq 0 (extraCount b Q))) _ (z::t) A b Q top span v c
   HA D T F Dates Checks _).
 refine (funded_restart n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l w0 f
   (map p (seq 0 (extraCount b Q))) rs G g gf z t span gap v c look Tr
   (proj1 R) (proj1 (proj2 (proj2 R))) _ W Al Pay S0).
 clear - L. unfold fourMore,pairsAt in *. lia.
Qed.
