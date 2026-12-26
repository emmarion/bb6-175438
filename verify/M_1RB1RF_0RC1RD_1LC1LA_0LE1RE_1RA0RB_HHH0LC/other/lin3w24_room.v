From L3 Require lin3e0_fastphi lin3e123_chk lin3e134_tok lin3e221_loop lin3e224_class lin3e35_kap lin3e368_origin lin3e36_res lin3e37_lean lin3e699_guard lin3e699_pin lin3e700_space lin3e707_token lin3e787_stop lin3e83_law lin3e92_crossz lin3f01_enter lin3f01_site lin3v21_four lin3v21_fser lin3w02_s16gen.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard lin3e699_pin lin3e700_space.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e699_pin lin3e700_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e0_fastphi lin3e37_lean lin3e134_tok lin3e368_origin lin3e36_res lin3e83_law lin3e35_kap lin3e700_space lin3e92_crossz lin3e224_class lin3e787_stop lin3f01_enter.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque trainRuns olderRuns trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e700_space.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma room_alg a u y w L : 64<=a -> 0<=u<=a -> 0<y -> 5*y<=1021*a -> 13*a<=60*y -> 5*w<=320*u+103+y -> 3*L=384*(a*a*a*a)-6 ->
 3*(a*a)+4*(512*(a*a*a*a)+24*a-y*(1920*(a*a*a)+96*(a*a)-4*a)+w-14)+36<=3*L.
Proof.
 intros A U Y Y5 H W E.
 assert (C3:0<=a*a*a) by nia.
 assert (T1:416*(a*a*a*a)<=y*(1920*(a*a*a))) by nia.
 assert (T2:1*(96*(a*a)-4*a)<=y*(96*(a*a)-4*a)) by (apply Z.mul_le_mono_nonneg_r;nia).
 assert (T3:y*(1920*(a*a*a)+96*(a*a)-4*a)=y*(1920*(a*a*a))+y*(96*(a*a)-4*a)) by ring.
 assert (T4:(13*a)*(96*(a*a)-4*a)<=(60*y)*(96*(a*a)-4*a)) by (apply Z.mul_le_mono_nonneg_r;[nia|exact H]).
 assert (T5:64*(a*a)<=a*(a*a)) by (apply Z.mul_le_mono_nonneg_r;nia).
 assert (T6:64*a<=a*a) by nia.
 rewrite T3. clear T3 C3. rewrite E.
 assert (T7:13*(96*(a*(a*a)))-52*(a*a)<=60*(y*(96*(a*a)-4*a))) by (replace (13*(96*(a*(a*a)))-52*(a*a)) with ((13*a)*(96*(a*a)-4*a)) by ring;lia).
 lia.
Qed.
Lemma six_value k : 3*Z.of_N (L6K k)=384*(2^pK k*2^pK k*2^pK k*2^pK k)-6.
Proof.
 pose proof (f_equal Z.of_N (lin3e0_fastphi.LpN_q (PK k))) as Q. rewrite <-lin3e0_fastphi.LpF_eq in Q.
 rewrite N2Z.inj_add,N2Z.inj_mul,N2Z.inj_pow in Q. change (Z.of_N 3) with 3 in Q. change (Z.of_N 1) with 1 in Q. change (Z.of_N 4) with 4 in Q.
 rewrite nat_N_Z in Q.
 assert (E:4^Z.of_nat (S (PK k))=64*(2^pK k*2^pK k*2^pK k*2^pK k)).
 { change 4 with (2^2) at 1. rewrite <-Z.pow_mul_r by lia. rewrite <-!Z.pow_add_r by (unfold pK;lia). change 64 with (2^6). rewrite <-Z.pow_add_r by (unfold pK;lia).
   f_equal. unfold PK,pK. lia. }
 rewrite E in Q. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6. revert Q. generalize (Z.of_N (lin3e0_fastphi.LpF (PK k))). clear. intros. lia.
Qed.
Lemma token_form k i j : (1<=k)%nat -> let a:=2^pK k in let y:=Yq k i j in
 tokJ k i j=512*(a*a*a*a)+24*a-y*(1920*(a*a*a)+96*(a*a)-4*a)+(320*uK k+103+y)/5.
Proof.
 intros K a y. unfold tokJ. cbv zeta. fold y. unfold Bq. cbv zeta. rewrite !p2_pow.
 assert (P:0<=pK k) by (unfold pK;lia).
 assert (E4:2^(4*pK k+9)=512*(a*a*a*a)).
 { unfold a. rewrite <-!Z.pow_add_r by lia. change 512 with (2^9). rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 assert (E3:2^(3*pK k+7)=128*(a*a*a)).
 { unfold a. rewrite <-!Z.pow_add_r by lia. change 128 with (2^7). rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 assert (E2:2^(2*pK k+5)=32*(a*a)).
 { unfold a. rewrite <-!Z.pow_add_r by lia. change 32 with (2^5). rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 rewrite E4,E3,E2,!(Z.pow_add_r 2 (pK k)) by lia. fold a. change (2^3) with 8. change (2^2) with 4. ring.
Qed.
Theorem lean_room n : let k:=level n in let q:=lastTurn k in
 (7<=k)%nat -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossFour -> 13*2^pK k<=60*256*1021*1021*lin3e699_pin.measured k q ->
 lin3v21_four.leanRoomFour n.
Proof.
 intros k q K7 Stop Edge.
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n K7)) as (K & J & E & I0 & _). fold k in K,J,E,I0.
 unfold lin3v21_four.leanRoomFour. cbv zeta. fold k. fold q. unfold lin3v21_fser.leanGap.
 set (kk:=(18+4*q)%nat) in *. set (d:=(3+2*(q+2))%nat) in *. set (j:=firstIndex false kk) in *.
 destruct (lin3f01_site.index_facts k kk 3 I0) as (_ & _ & _ & Ei & _). fold j in Ei.
 set (i:=(i0K k+(trailIndex k (kk+3)-2))%nat) in *.
 assert (Ii:i=(j+4)%nat) by (clear -Ei;lia). clearbody i. subst i.
 assert (U:Yq k j (2+d)=lin3e699_pin.measured k q) by (rewrite J;exact (lin3e699_guard.meter_formula k (q+2))).
 unfold largeExp in E.
 assert (I2:forall i c,(0<=lin3e134_tok.expZ i c)%Z -> Yq k (i+2) c=(256*Yq k i c)%Z) by (intros i' c;apply (lin3e134_tok.Yq_i2 k K)).
 assert (J1:forall i c,(2<=c)%nat -> (0<=lin3e134_tok.expZ i (S c))%Z -> (256*Yq k i (S c)=1021*Yq k i c)%Z) by (intros i' c;apply (lin3e134_tok.Yq_j1 k K)).
 pose proof (J1 j (2+d)%nat ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B0.
 pose proof (I2 j (S (2+d)) ltac:(unfold lin3e134_tok.expZ;lia)) as A0.
 pose proof (I2 (j+2)%nat (S (2+d)) ltac:(unfold lin3e134_tok.expZ;lia)) as A1.
 replace (j+2+2)%nat with (j+4)%nat in A1 by lia.
 pose proof (J1 (j+4)%nat (S (2+d)) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B1.
 pose proof (I2 (j+4)%nat (S (S (2+d))) ltac:(unfold lin3e134_tok.expZ;lia)) as A2.
 replace (S (S d)+2)%nat with (S (S (2+d))) by lia.
 set (y:=Yq k (j+4+2) (S (S (2+d)))) in *.
 pose proof (lin3w02_s16gen.measured_pos k q) as Mp.
 assert (Ey:y=256*1021*1021*lin3e699_pin.measured k q) by (rewrite <-U;clear -B0 A0 A1 B1 A2;lia).
 assert (Low:5*256*1021*lin3e699_pin.measured k q<2^pK k).
 { unfold lin3e787_stop.chooseStop in Stop. cbv zeta in Stop.
   repeat (match type of Stop with context[Z.leb ?x ?y]=>destruct (Z.leb_spec x y) end;try discriminate). assumption. }
 rewrite (token_form k _ _ ltac:(lia)). fold y.
 pose proof (six_value k) as Six.
 destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _).
 set (a:=2^pK k) in *.
 assert (Ap:0<pK k) by (unfold pK;lia).
 assert (Up:0<=uK k<=a).
 { pose proof (lin3e92_crossz.uK_l k ltac:(lia)) as Q1. pose proof (lin3e92_crossz.pK_l k) as Q2. pose proof (Z.pow_gt_lin_r 2 (pK k) ltac:(lia) ltac:(lia)) as Q3. fold a in Q3. lia. }
 assert (A64:64<=a).
 { unfold a. change 64 with (2^6). apply Z.pow_le_mono_r;[lia|]. unfold pK. lia. }
 assert (Dv:5*((320*uK k+103+y)/5)<=320*uK k+103+y) by (apply Z.mul_div_le;lia).
 assert (Yp:0<y) by (rewrite Ey;lia).
 pose proof (room_alg a (uK k) y ((320*uK k+103+y)/5) (Z.of_N (L6K k)) A64 Up Yp ltac:(rewrite Ey;lia) ltac:(rewrite Ey;lia) Dv Six) as Alg.
 match goal with |- _<=Z.of_N (Z.to_N (_-4*(?t/3)-12)) => pose proof (Z.mul_div_le t 3 ltac:(lia)) as D3;set (w:=t/3) in *;set (tt:=t) in * end.
 assert (Et:tt=512*(a*a*a*a)+24*a-y*(1920*(a*a*a)+96*(a*a)-4*a)+(320*uK k+103+y)/5-14) by reflexivity.
 assert (Fin:a*a<=Z.of_N (L6K k)-4*w-12) by (revert Alg D3;rewrite Et;clear;generalize (512*(a*a*a*a)+24*a-y*(1920*(a*a*a)+96*(a*a)-4*a)+(320*uK k+103+y)/5-14) (a*a) (Z.of_N (L6K k));intros;lia).
 rewrite Z2N.id by (pose proof (Z.square_nonneg a);lia).
 rewrite lin3e123_chk.p4_powz. replace (2^(2*Z.of_nat (P0K k))) with (a*a) by (unfold a;rewrite <-Z.pow_add_r by lia;f_equal;unfold pK;lia). exact Fin.
Qed.
