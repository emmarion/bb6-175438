(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import e105_to_e707_train e110_to_h08_path e184_to_e227_upper e20_to_ex5_tie e227_to_e335_child e259_to_i38_budget e308_factor_to_test
 e33_to_e115_p10 e450_to_xi2_site e477_to_f03_head e499_to_e512_hit e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e774_to_xf2_cut
 e83_to_e89_tokj e92_to_e509_factor h92_to_x75_band v16_to_xt6_lser v21_cthree_to_cthree.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3w24_room.
Import lin3e221_loop lin3e699_pin lin3e699_guard lin3e0_fastphi lin3e37_lean lin3e134_tok lin3e368_origin lin3e36_res lin3e83_law lin3e35_kap
 lin3e92_crossz lin3e224_class lin3e787_stop lin3f01_enter lin3e700_space.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate
 lin3e669_align.rootLen lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP lastTurn
 lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll trainRuns olderRuns trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
Lemma room_alg a u y w L : 64<=a -> 0<=u<=a -> 0<y -> 5*y<=1021*a -> 13*a<=60*y -> 5*w<=320*u+103+y -> 3*L=384*(a*a*a*a)-6 ->
 3*(a*a)+4*(512*(a*a*a*a)+24*a-y*(1920*(a*a*a)+96*(a*a)-4*a)+w-14)+36<=3*L.
Proof.
 intros A U Y Y5 H W E.
 assert (C3:0<=a*a*a) by nia.
 assert (T1:416*(a*a*a*a)<=y*(1920*(a*a*a))) by nia.
 assert (T2:1*(96*(a*a)-4*a)<=y*(96*(a*a)-4*a)) by (apply Z.mul_le_mono_nonneg_r;nia).
 assert (T3:y*(1920*(a*a*a)+96*(a*a)-4*a)=y*(1920*(a*a*a))+y*(96*(a*a)-4*a)) by ring.
 assert (T4:(13*a)*(96*(a*a)-4*a)<=(60*y)*(96*(a*a)-4*a)) by (apply Z.mul_le_mono_nonneg_r;[(clear - A E H T1 T2 Y Y5;nia)|exact H]).
 assert (T5:64*(a*a)<=a*(a*a)) by (apply Z.mul_le_mono_nonneg_r;nia).
 assert (T6:64*a<=a*a) by (clear - A H T1 T2 T4 T5 Y Y5;nia).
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
 (6<=k)%nat -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossFour -> 13*2^pK k<=60*256*1021*1021*lin3e699_pin.measured k q ->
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
 pose proof (J1 j (2+d)%nat ltac:(clear - d;lia) ltac:(unfold lin3e134_tok.expZ;(clear - E J K7 d j k q;lia))) as B0.
 pose proof (I2 j (S (2+d)) ltac:(unfold lin3e134_tok.expZ;lia)) as A0.
 pose proof (I2 (j+2)%nat (S (2+d)) ltac:(unfold lin3e134_tok.expZ;lia)) as A1.
 replace (j+2+2)%nat with (j+4)%nat in A1 by lia.
 pose proof (J1 (j+4)%nat (S (2+d)) ltac:(clear - d;lia) ltac:(unfold lin3e134_tok.expZ;(clear - E J K7 d j k q;lia))) as B1.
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
 { pose proof (lin3e92_crossz.uK_l k ltac:(lia)) as Q1. pose proof (lin3e92_crossz.pK_l k) as Q2. pose proof (Z.pow_gt_lin_r 2 (pK k) ltac:(clear;lia) ltac:(clear - Ap k;lia)) as Q3. fold a in Q3. lia. }
 assert (A64:64<=a).
 { unfold a. change 64 with (2^6). apply Z.pow_le_mono_r;[lia|]. unfold pK. lia. }
 assert (Dv:5*((320*uK k+103+y)/5)<=320*uK k+103+y) by (apply Z.mul_div_le;lia).
 assert (Yp:0<y) by (rewrite Ey;(clear - B0 Mp U d j k q;lia)).
 pose proof (room_alg a (uK k) y ((320*uK k+103+y)/5) (Z.of_N (L6K k)) A64 Up Yp ltac:(rewrite Ey;(clear - A2 B0 Ey Low U a d j k q y;lia)) ltac:(rewrite Ey;(clear - Edge a k q;lia)) Dv Six) as Alg.
 match goal with |- _<=Z.of_N (Z.to_N (_-4*(?t/3)-12)) => pose proof (Z.mul_div_le t 3 ltac:(clear;lia)) as D3;set (w:=t/3) in *;set (tt:=t) in * end.
 assert (Et:tt=512*(a*a*a*a)+24*a-y*(1920*(a*a*a)+96*(a*a)-4*a)+(320*uK k+103+y)/5-14) by reflexivity.
 assert (Fin:a*a<=Z.of_N (L6K k)-4*w-12) by (revert Alg D3;rewrite Et;clear;generalize (512*(a*a*a*a)+24*a-y*(1920*(a*a*a)+96*(a*a)-4*a)+(320*uK k+103+y)/5-14) (a*a) (Z.of_N (L6K k));intros;lia).
 rewrite Z2N.id by (pose proof (Z.square_nonneg a);(clear - A64 Fin Six a k tt w;lia)).
 rewrite lin3e123_chk.p4_powz. replace (2^(2*Z.of_nat (P0K k))) with (a*a) by (unfold a;rewrite <-Z.pow_add_r by (clear - Ap k;lia);f_equal;unfold pK;(clear - k;lia)). exact Fin.
Qed.
End lin3w24_room.

Module lin3v20_lfour.
Import lin3e83_law Znumtheory Zpow_facts lin3e35_kap lin3e36_res lin3e221_loop lin3e227_relay lin3h05_origin.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Opaque balanceAt.
Definition fourT n := S (S (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true (lastTurnL (level n))))))).
Definition fourH n := S (S (S (lin3h05_origin.pairsO true (lastTurnL (level n))))).
Definition fourI n := lin3e36_res.i0K (level n)+(lin3h94_tail.trailIndexO (level n) true (fourH n)-2).
Definition qeFour n :=
 4*PK (level n)+12+lin3h94_tail.turnsLeftO true (S n) (fourH n)*(PK (level n)+3)+fourT n.
End lin3v20_lfour.

Module lin3w08_flag.
Import lin3e27_geo lin3e36_res lin3e83_law lin3e227_relay lin3e308_gate lin3e308_test lin3e221_loop lin3e368_origin lin3e787_stop lin3h05_origin
 lin3h92_meter.
Local Open Scope Z_scope.
Local Opaque pK lin3e35_kap.P0K Yq Z.pow lastTurnL.
Lemma yq_line k i j a b y : (0<=4*Z.of_nat i-6-8*Z.of_nat (j-2)) ->
 Z.of_nat (j-2)=2+a+2*b -> 4*Z.of_nat i-6-8*Z.of_nat (j-2)=46+y+16*b -> 0<=a -> 0<=b -> 0<=y ->
 Yq k i j=1021^a*2^y*(Yq k 17 4*lam2^b).
Proof.
 intros P E1 E2 A B Y.
Local Transparent Yq.
unfold Yq.
Local Opaque Yq.
rewrite !p2_pow,E1. rewrite E1 in E2. rewrite E2.
 change (Z.of_nat (4-2)) with 2. change (4*Z.of_nat 17-6-8*2) with 46. change lam2 with (1021^2*2^16).
 rewrite (Z.pow_mul_l (1021^2) (2^16)),!Z.pow_add_r by lia. rewrite (Z.pow_mul_r 1021 2),(Z.pow_mul_r 2 16) by lia. ring.
Qed.
End lin3w08_flag.

Module lin3xj2_room.
(* the room of the lean unit inside CrossFour's closing six-gap, over the line's origin and meter: 13*2^pK <= 60*256*1021^2*y gives a gap of at least 4^P0 behind it. *)
Import lin3e221_loop lin3e699_pin lin3e699_guard lin3e0_fastphi lin3e37_lean lin3e134_tok lin3e368_origin lin3e36_res lin3e83_law lin3e35_kap
 lin3e92_crossz lin3e224_class lin3e787_stop lin3f01_enter lin3e700_space lin3w24_room lin3e93_sweep lin3e227_relay lin3h05_origin lin3h92_meter
 lin3h94_tail.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate
 lin3e669_align.rootLen lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP lastTurn
 lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll trainRuns olderRuns trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits lastTurnL.
Lemma fourI_val n : 7<=level n -> first_dateO true (level n)<=lastTurnL (level n) -> lin3v20_lfour.fourI n=37+8*lastTurnL (level n).
Proof.
 intros K FD. unfold lin3v20_lfour.fourI,lin3v20_lfour.fourH,trailIndexO,pairBase,firstIndex,pairsO.
 cbn [origin]. apply correct_dateO in FD. cbn [origin] in FD.
 assert (Hk:i0K (level n)<=level n) by (unfold i0K;pose proof (Nat.div_mod (level n) 2 ltac:(lia)) as H;clear - K H;lia).
 revert FD Hk. generalize (i0K (level n)). clear. intros. lia.
Qed.
Lemma fourT_val n : lin3v20_lfour.fourT n=8+2*lastTurnL (level n).
Proof. unfold lin3v20_lfour.fourT. unfold twoExtra,countO. cbn [origin]. clear. lia. Qed.
Local Open Scope Z_scope.
Definition leanEdge n : Prop := 13*2^pK (level n)<=60*256*1021*1021*measuredL (level n) (lastTurnL (level n)).
Definition leanRoomL n : Prop := p4 (P0K (level n))<=Z.of_N (lin3v21_fser.leanGap (level n) (lin3v20_lfour.fourI n) (lin3v20_lfour.fourT n) (L6K (level n))).
Theorem lean_roomL n : let k:=level n in let q:=lastTurnL k in let y0:=measuredL k q in
 (7<=k)%nat -> (first_dateO true k<=q)%nat -> 0<y0 -> 5*256*1021*y0<2^pK k -> leanEdge n -> leanRoomL n.
Proof.
 intros k q y0 K FD Mp Low Edge. unfold leanEdge in Edge. unfold leanRoomL. fold k in Edge |- *. fold q in Edge. fold y0 in Edge.
 unfold lin3v21_fser.leanGap. rewrite (fourI_val n K FD),(fourT_val n). fold k. fold q.
 replace (37+8*q)%nat with (17+8*(q+2)+4)%nat by (clear;lia). replace (8+2*q)%nat with (S (S (2+2*(q+2))))%nat by (clear;lia).
 set (j:=(17+8*(q+2))%nat). set (d:=(2+2*(q+2))%nat).
 assert (U:Yq k j (2+d)=y0) by exact (meter_formulaL k (q+2)).
 assert (E:(j=4*d+9)%nat /\ (6<=d)%nat) by (unfold j,d;clear;lia).
 clearbody j d. pose proof K as K7. assert (K':(3<=k)%nat) by (clear -K;lia). clear K. rename K' into K.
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
 assert (Ey:y=256*1021*1021*y0) by (rewrite <-U;clear -B0 A0 A1 B1 A2;lia).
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
 assert (Yp:0<y) by (rewrite Ey;(clear - A0 A1 B0 B1 Mp U k q y0;lia)).
 pose proof (room_alg a (uK k) y ((320*uK k+103+y)/5) (Z.of_N (L6K k)) A64 Up Yp ltac:(rewrite Ey;(clear - Low a y0;lia)) ltac:(rewrite Ey;(clear - Edge a y0;lia)) Dv Six) as Alg.
 match goal with |- _<=Z.of_N (Z.to_N (_-4*(?t/3)-12)) => pose proof (Z.mul_div_le t 3 ltac:(lia)) as D3;set (w:=t/3) in *;set (tt:=t) in * end.
 assert (Et:tt=512*(a*a*a*a)+24*a-y*(1920*(a*a*a)+96*(a*a)-4*a)+(320*uK k+103+y)/5-14) by reflexivity.
 assert (Fin:a*a<=Z.of_N (L6K k)-4*w-12) by (revert Alg D3;rewrite Et;clear;generalize (512*(a*a*a*a)+24*a-y*(1920*(a*a*a)+96*(a*a)-4*a)+(320*uK k+103+y)/5-14) (a*a) (Z.of_N (L6K k));intros;(clear - Alg D3 a k w y;lia)).
 rewrite Z2N.id by (pose proof (Z.square_nonneg a);lia).
 rewrite lin3e123_chk.p4_powz. replace (2^(2*Z.of_nat (P0K k))) with (a*a) by (unfold a;rewrite <-Z.pow_add_r by (clear - Ap k;lia);f_equal;unfold pK;(clear - k;lia)). exact Fin.
Qed.
End lin3xj2_room.

Module lin3xm8_room.
(* 13*2^pK <= 60*1021*y leaves 4^P0 cells of CrossTwo's six-gap behind the lean unit (pair meter, any route on it). *)
Import lin3e221_loop lin3e699_pin lin3e699_guard lin3e0_fastphi lin3e37_lean lin3e134_tok lin3e368_origin lin3e36_res lin3e83_law lin3e35_kap
 lin3e92_crossz lin3e224_class lin3e787_stop lin3f01_enter lin3e700_space.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate
 lin3e669_align.rootLen lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP lastTurn
 lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll trainRuns olderRuns trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
Definition leanRoomTwo n : Prop :=
 let k:=level n in let q:=lastTurn k in
 lin3e93_sweep.p4 (P0K k)<=Z.of_N (lin3v21_fser.leanGap k (i0K k+(trailIndex k (S (18+4*q))-2))%nat (S (3+2*(q+2))) (L6K k)).
Theorem lean_roomTwo n : let k:=level n in let q:=lastTurn k in
 (6<=k)%nat -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo -> 13*2^pK k<=60*1021*lin3e699_pin.measured k q ->
 leanRoomTwo n.
Proof.
 intros k q K7 Stop Edge.
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n K7)) as (K & J & E & I0 & _). fold k in K,J,E,I0.
 unfold leanRoomTwo. cbv zeta. fold k. fold q. unfold lin3v21_fser.leanGap.
 set (kk:=(18+4*q)%nat) in *. set (d:=(3+2*(q+2))%nat) in *. set (j:=firstIndex false kk) in *.
 destruct (lin3f01_site.index_facts k kk 1 I0) as (_ & _ & _ & Ei & _). fold j in Ei. replace (kk+1)%nat with (S kk) in Ei by lia.
 set (i:=(i0K k+(trailIndex k (S kk)-2))%nat) in *.
 assert (Ii:i=j) by (clear -Ei;lia). clearbody i. subst i.
 assert (U:Yq k j (2+d)=lin3e699_pin.measured k q) by (rewrite J;exact (lin3e699_guard.meter_formula k (q+2))).
 unfold largeExp in E.
 assert (I2:forall i c,(0<=lin3e134_tok.expZ i c)%Z -> Yq k (i+2) c=(256*Yq k i c)%Z) by (intros i' c;apply (lin3e134_tok.Yq_i2 k K)).
 assert (J1:forall i c,(2<=c)%nat -> (0<=lin3e134_tok.expZ i (S c))%Z -> (256*Yq k i (S c)=1021*Yq k i c)%Z) by (intros i' c;apply (lin3e134_tok.Yq_j1 k K)).
 pose proof (J1 j (2+d)%nat ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B0.
 pose proof (I2 j (S (2+d)) ltac:(unfold lin3e134_tok.expZ;lia)) as A0.
 replace (S d+2)%nat with (S (2+d)) by lia.
 set (y:=Yq k (j+2) (S (2+d))) in *.
 pose proof (lin3w02_s16gen.measured_pos k q) as Mp.
 assert (Ey:y=1021*lin3e699_pin.measured k q) by (rewrite <-U;clear -B0 A0;lia).
 assert (Low:5*lin3e699_pin.measured k q<2^pK k).
 { unfold lin3e787_stop.chooseStop in Stop. cbv zeta in Stop.
   repeat (match type of Stop with context[Z.leb ?x ?y]=>destruct (Z.leb_spec x y) end;try discriminate). assumption. }
 rewrite (lin3w24_room.token_form k _ _ ltac:(lia)). fold y.
 pose proof (lin3w24_room.six_value k) as Six.
 destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _).
 set (a:=2^pK k) in *.
 assert (Ap:0<pK k) by (unfold pK;lia).
 assert (Up:0<=uK k<=a).
 { pose proof (lin3e92_crossz.uK_l k ltac:(lia)) as Q1. pose proof (lin3e92_crossz.pK_l k) as Q2. pose proof (Z.pow_gt_lin_r 2 (pK k) ltac:(clear;lia) ltac:(clear - Ap k;lia)) as Q3. fold a in Q3. lia. }
 assert (A64:64<=a).
 { unfold a. change 64 with (2^6). apply Z.pow_le_mono_r;[lia|]. unfold pK. lia. }
 assert (Dv:5*((320*uK k+103+y)/5)<=320*uK k+103+y) by (apply Z.mul_div_le;lia).
 assert (Yp:0<y) by (rewrite Ey;lia).
 pose proof (lin3w24_room.room_alg a (uK k) y ((320*uK k+103+y)/5) (Z.of_N (L6K k)) A64 Up Yp ltac:(rewrite Ey;(clear - B0 Low U a d j k q;lia)) ltac:(rewrite Ey;(clear - Edge a k q;lia)) Dv Six) as Alg.
 match goal with |- _<=Z.of_N (Z.to_N (_-4*(?t/3)-12)) => pose proof (Z.mul_div_le t 3 ltac:(clear;lia)) as D3;set (w:=t/3) in *;set (tt:=t) in * end.
 assert (Et:tt=512*(a*a*a*a)+24*a-y*(1920*(a*a*a)+96*(a*a)-4*a)+(320*uK k+103+y)/5-14) by reflexivity.
 assert (Fin:a*a<=Z.of_N (L6K k)-4*w-12) by (revert Alg D3;rewrite Et;clear;generalize (512*(a*a*a*a)+24*a-y*(1920*(a*a*a)+96*(a*a)-4*a)+(320*uK k+103+y)/5-14) (a*a) (Z.of_N (L6K k));intros;lia).
 rewrite Z2N.id by (pose proof (Z.square_nonneg a);(clear - A64 Fin Six a k tt w;lia)).
 rewrite lin3e123_chk.p4_powz. replace (2^(2*Z.of_nat (P0K k))) with (a*a) by (unfold a;rewrite <-Z.pow_add_r by (clear - Ap k;lia);f_equal;unfold pK;(clear - k;lia)). exact Fin.
Qed.
Lemma twoRoom_lean n : (6<=level n)%nat -> leanRoomTwo n -> lin3xm8_site.twoRoom n (lastTurn (level n)).
Proof.
 intros K H. unfold leanRoomTwo,lin3xm8_site.twoRoom in *. cbv zeta in *. right.
 pose proof (proj1 (proj2 (lin3e707_token.large_scale (level n) ltac:(lia)))) as Big.
 unfold lin3v09_head.exactRoom. unfold lin3v21_fser.leanGap in H. lia.
Qed.
End lin3xm8_room.

Module lin3xm9_room.
(* the room of the lean unit inside CrossTwo's closing six-gap, over the line's origin and meter: 13*2^pK <= 60*1021*y gives a gap of at least 4^P0 behind it. The same as lin3xj2_room.lean_roomL, with CrossTwo's indices. *)
(* the two indices of the trail's closing gap at a CrossTwo stop, last turn q: i = 33+8q, t = 7+2q *)
Import lin3e221_loop lin3e699_pin lin3e699_guard lin3e0_fastphi lin3e37_lean lin3e134_tok lin3e368_origin lin3e36_res lin3e83_law lin3e35_kap
 lin3e92_crossz lin3e224_class lin3e787_stop lin3f01_enter lin3e700_space lin3w24_room lin3e93_sweep lin3e227_relay lin3h05_origin lin3h92_meter
 lin3h94_tail.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate
 lin3e669_align.rootLen lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP lastTurn
 lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll trainRuns olderRuns trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits lastTurnL.
Definition twoI n : nat := let k:=level n in let h:=S (pairsO true (lastTurnL k)) in i0K k+(trailIndexO k true h-2).
Definition twoT n : nat := S (twoExtra (S (S (countO true (lastTurnL (level n)))))).
Lemma twoI_val n : first_dateO true (level n)<=lastTurnL (level n) -> twoI n=33+8*lastTurnL (level n).
Proof.
 intros FD. unfold twoI,trailIndexO,pairBase,firstIndex,pairsO.
 cbn [origin]. apply correct_dateO in FD. cbn [origin] in FD.
 assert (Hk:i0K (level n)<=level n) by (unfold i0K;pose proof (Nat.div_mod (level n) 2 ltac:(lia)) as H;unfold level in *;clear - H;lia).
 revert FD Hk. generalize (i0K (level n)). clear. intros. lia.
Qed.
Lemma twoT_val n : twoT n=7+2*lastTurnL (level n).
Proof. unfold twoT. unfold twoExtra,countO. cbn [origin]. clear. lia. Qed.
Local Open Scope Z_scope.
Definition twoEdge n : Prop := 13*2^pK (level n)<=60*1021*measuredL (level n) (lastTurnL (level n)).
Definition twoRoomL n : Prop := p4 (P0K (level n))<=Z.of_N (lin3v21_fser.leanGap (level n) (twoI n) (twoT n) (L6K (level n))).
Theorem lean_roomTwo n : let k:=level n in let q:=lastTurnL k in let y0:=measuredL k q in
 (7<=k)%nat -> (first_dateO true k<=q)%nat -> 0<y0 -> 5*y0<2^pK k -> twoEdge n -> twoRoomL n.
Proof.
 intros k q y0 K FD Mp Low Edge. unfold twoEdge in Edge. unfold twoRoomL. fold k in Edge |- *. fold q in Edge. fold y0 in Edge.
 unfold lin3v21_fser.leanGap. rewrite (twoI_val n FD),(twoT_val n). fold k. fold q.
 replace (33+8*q)%nat with (17+8*(q+2))%nat by (clear;lia). replace (7+2*q)%nat with (S (2+2*(q+2)))%nat by (clear;lia).
 set (j:=(17+8*(q+2))%nat). set (d:=(2+2*(q+2))%nat).
 assert (U:Yq k j (2+d)=y0) by exact (meter_formulaL k (q+2)).
 assert (E:(j=4*d+9)%nat /\ (6<=d)%nat) by (unfold j,d;clear;lia).
 clearbody j d. pose proof K as K7. assert (K':(3<=k)%nat) by (clear -K;lia). clear K. rename K' into K.
 assert (I2:forall i c,(0<=lin3e134_tok.expZ i c)%Z -> Yq k (i+2) c=(256*Yq k i c)%Z) by (intros i' c;apply (lin3e134_tok.Yq_i2 k K)).
 assert (J1:forall i c,(2<=c)%nat -> (0<=lin3e134_tok.expZ i (S c))%Z -> (256*Yq k i (S c)=1021*Yq k i c)%Z) by (intros i' c;apply (lin3e134_tok.Yq_j1 k K)).
 pose proof (J1 j (2+d)%nat ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B0.
 pose proof (I2 j (S (2+d)) ltac:(unfold lin3e134_tok.expZ;lia)) as A0.
 replace (S d+2)%nat with (S (2+d)) by lia.
 set (y:=Yq k (j+2) (S (2+d))) in *.
 assert (Ey:y=1021*y0) by (rewrite <-U;clear -B0 A0;lia).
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
 pose proof (room_alg a (uK k) y ((320*uK k+103+y)/5) (Z.of_N (L6K k)) A64 Up Yp ltac:(rewrite Ey;(clear - Low a y0;lia)) ltac:(rewrite Ey;(clear - Edge a y0;lia)) Dv Six) as Alg.
 match goal with |- _<=Z.of_N (Z.to_N (_-4*(?t/3)-12)) => pose proof (Z.mul_div_le t 3 ltac:(lia)) as D3;set (w:=t/3) in *;set (tt:=t) in * end.
 assert (Et:tt=512*(a*a*a*a)+24*a-y*(1920*(a*a*a)+96*(a*a)-4*a)+(320*uK k+103+y)/5-14) by reflexivity.
 assert (Fin:a*a<=Z.of_N (L6K k)-4*w-12) by (revert Alg D3;rewrite Et;clear;generalize (512*(a*a*a*a)+24*a-y*(1920*(a*a*a)+96*(a*a)-4*a)+(320*uK k+103+y)/5-14) (a*a) (Z.of_N (L6K k));intros;lia).
 rewrite Z2N.id by (pose proof (Z.square_nonneg a);(clear - A64 Fin Six a k tt w;lia)).
 rewrite lin3e123_chk.p4_powz. replace (2^(2*Z.of_nat (P0K k))) with (a*a) by (unfold a;rewrite <-Z.pow_add_r by (clear - Ap k;lia);f_equal;unfold pK;(clear - k;lia)). exact Fin.
Qed.
End lin3xm9_room.
