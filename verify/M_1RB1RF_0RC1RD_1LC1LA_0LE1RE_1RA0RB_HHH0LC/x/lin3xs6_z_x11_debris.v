(* lin3xs6_z_x11_debris: lin3x11_debris WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x11_debris. *)
From BusyCoq Require BB62 Individual62.
From L3 Require lin3b1_jump lin3b2_rle lin3e0_fastphi lin3e105_skel lin3e111_int lin3e123_tg lin3e17_ret lin3e20_zone lin3e331_unit lin3e35_hcr lin3e525_tick lin3e707_cost lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e77_real lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i42_link lin3xs6_z_i42_link lin3m2_ahalf lin3v07_zero lin3xs6_z_v07_zero lin3v13_slot lin3xs6_z_v13_slot.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e0_fastphi lin3e20_zone lin3e35_hcr lin3e105_skel lin3e111_int lin3e123_tg lin3e331_unit lin3e525_tick lin3e707_cost lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e77_real lin3e17_ret lin3e105_skel lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3e707_cost lin3f27_link lin3xs6_z_f27_link lin3e714_step lin3xs6_z_e714_step lin3h97_link lin3xs6_z_h97_link lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3i42_link lin3xs6_z_i42_link lin3i03_meter.
From L3 Require Import lin3v13_slot lin3xs6_z_v13_slot.
From L3 Require Import lin3x11_debris.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Transparent lin3e716_iter.rearAfter lin3e716_iter.savedCount.
Local Notation bnE := lin3v07_zero.bnE.
Local Notation LpN := lin3b1_jump.LpN.
Local Notation rN := lin3e105_skel.rN.
Lemma debris_tail mg P A M N0 q a :
 rOK (mg+1) -> 128<=P -> debrisOK P A M N0 -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 margin (mg+1) (p4 (Pnx P)) KE 1 (S q) 2 a ->
 exists obj len e,StepM a obj len e /\ stateG (mg+1) (Pnx P) (F1,3) (q+2*P+7) e /\
  forall T,den (trailRuns [A;M] (sRuns (lin3m2_ahalf.WOv (2*P+2))++(S0,N0)::T)) 0inf=obj (den T 0inf).
Proof.
 intros R1 L (Ar & Ab & Mr & Mb & Nb & Nw & Nr) Q Lim H. set (p:=2*P+1) in *. set (C:=Pnx P) in *.
 assert (I:128<=C) by (unfold C,Pnx;lia).
 pose proof (big_price _ I) as X1.
 assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply p4_mono;unfold C,Pnx;lia).
 pose proof (small_cost P (S q) L ltac:(unfold limit in Lim;lia)) as S1.
 pose proof (small_cost P (S (S q)) L ltac:(unfold limit in Lim;lia)) as S2.
 pose proof (small_cost P (S (S (S q))) L ltac:(unfold limit in Lim;lia)) as S3.
 destruct (bank_marker (mg+1) (p4 C) KE 1 (S q) 2 a A R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) H ltac:(cbn [mkGc];apply N2Z.is_nonneg) Ab) as (b & E1 & H1).
 rewrite Ar in H1.
 destruct (bank_marker (mg+1) (p4 C) KE 1 (S (S q)) 3 b M R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)) as (c & E2 & H2).
 rewrite Mr in H2.
 assert (Lz:(Z.of_N (6*LpN p)=2*p4 (S p)-2)%Z).
 { pose proof (pow4_L p) as F. rewrite <-p4_eq in F. lia. }
 assert (Up1:(p4 P<=p4 (S p))%Z) by (apply p4_mono;unfold p;lia).
 assert (Up2:(p4 (S p)<=p4 C)%Z) by (apply p4_mono;unfold p,C,Pnx;lia).
 assert (P64:(64<=p4 P)%Z) by exact (big_price _ L).
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as L1.
 pose proof (small_cost p (S (S (S q))+p+1) ltac:(unfold p;lia)
   ltac:(unfold p,limit in *;rewrite !Nat.pow_2_r in *;nia)) as S4.
 destruct (lin3xs6_z_v07_zero.zero_word (mg+1) C p (S (S (S q))) c N0 R1 I ltac:(unfold p,C,Pnx;lia) ltac:(lia)
   ltac:(assert (T0:q+3*P+12<=limit C) by lia;unfold p;assert (T1:q+2*P+6<=limit C) by lia;lia)
   ltac:(lia) ltac:(lia) Nb
   ltac:(split;[|exact (proj2 Nw)];pose proof (p4_mono p C ltac:(unfold p,C,Pnx;lia));lia) H2) as (e & E3 & H3).
 rewrite Nr in H3.
 pose proof (trainM_ok [A;M] a c ltac:(cbn [vtrain];rewrite E1,E2;reflexivity)) as T1.
 do 2 eexists. exists e. split;[exact (StepM_trans _ _ _ _ _ _ _ T1 (lin3v07_zero.zero_motion _ _ _ _ E3))|]. split.
 - unfold stateG. cbn [fst snd fK sH]. replace (q+2*P+7) with (S (S (S q))+p+3) by (unfold p;lia). exact H3.
 - intro T. cbv beta. rewrite trailRuns_den,markers,sRuns_den. cbn [den].
   replace (2*P+2) with (S p) by (unfold p;lia). rewrite lin3e77_real.WOv_fzB by (unfold p;lia). reflexivity.
Qed.
Theorem bottom_debris mg P (fr:front) A M N0 q s :
 rOK mg -> rOK (mg+1) -> 128<=P -> debrisOK P A M N0 -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 (fr=FE /\ stateG mg P (FE,3) q s \/ fr=FV /\ stateG mg P (FV,3) (S q) s) ->
 exists obj len e,StepM s obj len e /\ stateG (mg+1) (Pnx P) (F1,3) (q+2*P+7) e /\
  forall T,den (debrisRuns P A M N0 T) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1 L D Q Lim H. set (C:=Pnx P) in *.
 assert (I:128<=C) by (unfold C,Pnx;lia).
 pose proof (big_price _ I) as X1.
 assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply p4_mono;unfold C,Pnx;lia).
 pose proof (small_cost P q L ltac:(unfold limit in Lim;lia)) as S0'.
 pose proof (small_cost P (S q) L ltac:(unfold limit in Lim;lia)) as S1'.
 assert (G:(p4 P<=Z.of_N (lin3e525_tick.sixGap P)<=64*p4 P)%Z).
 { unfold lin3e525_tick.sixGap. split;[|exact (proj2 (lin3e707_train.six_bound P P (le_n _)))].
   rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L P) as E. rewrite <-p4_eq,p4S' in E. pose proof (big_price P L). lia. }
 assert (Mk:exists a,vmk s (lin3e525_tick.sixGap P)=Some a /\ margin (mg+1) (p4 C) KE 1 (S q) 2 a).
 { destruct H as [[_ H]|[_ H]];unfold stateG in H;cbn [fst snd fK sH] in H.
   - pose proof (lift_any mg (p4 P) C KE 1 q 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
     destruct (bank_marker (mg+1) (p4 C) KE 1 q 3 s (lin3e525_tick.sixGap P) R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)) as (a & E & V).
     unfold lin3e525_tick.sixGap in V. rewrite lin3e111_int.six_res in V. exists a. exact (conj E V).
   - pose proof (lift_any mg (p4 P) C KV 1 (S q) 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
     destruct (rejoin_any (mg+1) (p4 C) 1 (S q) s (lin3e525_tick.sixGap P) R X1 ltac:(lia) ltac:(lia) H1 ltac:(lia) ltac:(lia)) as (a & E & V).
     unfold lin3e525_tick.sixGap in V. rewrite lin3e111_int.six_res in V. exists a. exact (conj E V). }
 destruct Mk as (a & E & V).
 destruct (debris_tail mg P A M N0 q a R1 L D Q Lim V) as (o & l & e & Run & St & Eq).
 pose proof (trainM_ok [lin3e525_tick.sixGap P] s a ltac:(cbn [vtrain];rewrite E;reflexivity)) as T1.
 do 2 eexists. exists e. split;[exact (StepM_trans _ _ _ _ _ _ _ T1 Run)|]. split;[exact St|].
 intro T. unfold debrisRuns. rewrite trailRuns_den,markers. cbv beta. rewrite <-Eq. reflexivity.
Qed.
