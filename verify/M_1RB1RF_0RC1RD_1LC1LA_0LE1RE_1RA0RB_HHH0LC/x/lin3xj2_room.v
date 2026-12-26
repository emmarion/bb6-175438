(* lin3xj2_room: the room of the lean unit inside CrossFour's closing six-gap, over the LINE's origin and meter: 13*2^pK <= 60*256*1021^2*y gives a gap of at least 4^P0 behind it.  Text: lin3w24_room.lean_room; its algebra lemmas are used as they are. *)
From L3 Require lin3w24_room lin3w08_flag lin3h05_origin lin3h92_meter lin3h94_tail lin3e227_relay lin3v20_lfour lin3v20_tail4 lin3e0_fastphi lin3e123_chk lin3e134_tok lin3e221_loop lin3e224_class lin3e35_kap lin3e368_origin lin3e36_res lin3e37_lean lin3e699_guard lin3e699_pin lin3e700_space lin3e707_token lin3e787_stop lin3e83_law lin3e92_crossz lin3f01_enter lin3f01_site lin3v21_four lin3v21_fser lin3w02_s16gen.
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
Import lin3w24_room.
From L3 Require Import lin3e93_sweep lin3e227_relay lin3h05_origin lin3h92_meter lin3h94_tail.
Local Opaque lastTurnL.
Local Open Scope nat_scope.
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
 assert (Yp:0<y) by (rewrite Ey;lia).
 pose proof (room_alg a (uK k) y ((320*uK k+103+y)/5) (Z.of_N (L6K k)) A64 Up Yp ltac:(rewrite Ey;lia) ltac:(rewrite Ey;lia) Dv Six) as Alg.
 match goal with |- _<=Z.of_N (Z.to_N (_-4*(?t/3)-12)) => pose proof (Z.mul_div_le t 3 ltac:(lia)) as D3;set (w:=t/3) in *;set (tt:=t) in * end.
 assert (Et:tt=512*(a*a*a*a)+24*a-y*(1920*(a*a*a)+96*(a*a)-4*a)+(320*uK k+103+y)/5-14) by reflexivity.
 assert (Fin:a*a<=Z.of_N (L6K k)-4*w-12) by (revert Alg D3;rewrite Et;clear;generalize (512*(a*a*a*a)+24*a-y*(1920*(a*a*a)+96*(a*a)-4*a)+(320*uK k+103+y)/5-14) (a*a) (Z.of_N (L6K k));intros;lia).
 rewrite Z2N.id by (pose proof (Z.square_nonneg a);lia).
 rewrite lin3e123_chk.p4_powz. replace (2^(2*Z.of_nat (P0K k))) with (a*a) by (unfold a;rewrite <-Z.pow_add_r by lia;f_equal;unfold pK;lia). exact Fin.
Qed.
