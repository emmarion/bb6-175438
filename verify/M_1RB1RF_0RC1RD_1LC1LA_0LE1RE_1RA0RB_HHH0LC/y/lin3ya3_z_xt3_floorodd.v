(* lin3ya3_z_xt3_floorodd: lin3xt3_floorodd over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From L3 Require lin3e111_marg lin3e137_cnt lin3e27_geo lin3e35_kap lin3e653_find lin3e653_site lin3e699_guard lin3e699_pin lin3e712_rest lin3e729_caller lin3e786_fields lin3e93_sweep lin3f01_enter lin3f01_trail.
From L3 Require lin3e671_law lin3e786_test lin3v18_second lin3w11_rows lin3ya0_z_w48_c_w11_tests lin3w48_c_w12_level lin3w48_c_w18_low lin3ya0_z_w48_fast lin3ya0_z_xe6_ap.
From L3 Require Import lin3e786_test.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e38_lvl lin3e41_tow lin3e227_upper lin3e573_order lin3e659_bound lin3e671_law.
Import ListNotations.
From L3 Require Import lin3e716_iter.
From L3 Require Import lin3e671_law.
From L3 Require Import lin3e668_law lin3e786_switch lin3f10_guard lin3xs6_z_f10_guard.
From L3 Require Import lin3e41_fin lin3e437_six lin3e554_source lin3e653_start lin3e570_row lin3e725_tag.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e671_law lin3e786_switch lin3e83_law.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e659_bound lin3e716_iter.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e725_tag lin3e786_switch lin3e668_law.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3e653_start lin3f27_link lin3xs6_z_f27_link.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test lin3e695_turn.
From L3 Require Import lin3e570_row lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3f56_lean lin3e716_iter lin3e665_align lin3e695_turn lin3e725_tag lin3e41_fin lin3e695_edge lin3f58_keep lin3e653_start.
From L3 Require Import lin3e725_tag lin3f27_link lin3xs6_z_f27_link.
From L3 Require lin3ya3_z_xt7_rows lin3xt3_floor.
From L3 Require Import lin3w48_pow lin3ya0_z_w48_pow lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3w48_c_w17_two lin3ya0_z_w48_c_w17_two lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xt3_floorodd.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker valueAt rowPrice tollL rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation finalK k := (finalCall (lin3e671_law.rootDate k)).
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Transparent lin3ya3_z_xt7_rows.over20T.
Local Open Scope nat_scope.
Definition over20E (e:ent) (U I X:Z) : bool := (0<=?X)%Z &&& leZ (mulU (2^18+1,0)%Z (eTU e)) (mulD (2^20,0)%Z (mulD (gDe e U I) (eKL e))).
Lemma over20_e k j U I X : over20E (direct k X j) U I X=lin3ya3_z_xt7_rows.over20T k j U I X. Proof. entry over20E lin3ya3_z_xt7_rows.over20T. Qed.
Definition odd20T k (X F U2:Z) : bool :=
 (lin3ya0_z_w48_c_w11_tests.safeT k 0 (U2-1) X && lin3ya3_z_xt7_rows.over20T k 0 U2 (U2/2) X && lin3ya0_z_xe6_ap.underAT k 0 U2 (U2/2) X
  && lin3ya0_z_w48_c_w11_tests.highT k 0 (U2+1) ((U2+1)/2) X && lin3ya0_z_w48_c_w11_tests.highT k 0 (U2+1) ((U2+1)/2-2) X && lin3ya0_z_w48_c_w11_tests.zeroT k 0 F X
  && (U2 mod 2=?1) && (U2+1<=?F) && (2*(8*Z.of_nat k+64)<=?U2))%Z%bool.
Local Opaque lin3ya0_z_w48_c_w11_tests.safeT lin3ya0_z_w48_c_w11_tests.highT lin3ya0_z_w48_c_w11_tests.zeroT lin3ya3_z_xt7_rows.over20T lin3ya0_z_xe6_ap.underAT.
Theorem odd20_facts k X F U2 : 7<=k -> pK k=X -> Z.of_nat (finalK k)=F -> odd20T k X F U2=true ->
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 Z.of_nat x=U2 /\ secondToll k=false /\ lin3e786_test.secondOK k=true /\ x mod 2=1 /\ lin3v18_second.lowOK k /\ x<finalK k /\ 2*(8*k+64)<=x /\
 (tollL (dP d)<=rowPrice d r (S x))%Z /\ wideMarker d r (S x)+2<=S x/2 /\ 0<wideMarker d r (finalK k).
Proof.
 intros K EX EF T d r x. unfold odd20T in T. repeat rewrite Bool.andb_true_iff in T.
 destruct T as ((((((((T1 & T2) & T3) & T4) & T5) & T6) & T7) & T8) & T9).
 apply Z.eqb_eq in T7. apply Z.leb_le in T8. apply Z.leb_le in T9.
 assert (Eh:exists h,Z.of_nat (S h)=U2) by (exists (Z.to_nat (U2-1));lia). destruct Eh as (h & EU).
 pose proof (lin3w11_rows.half_le (S h)) as Hf.
 assert (E2:Z.of_nat (S h/2)=(U2/2)%Z) by (rewrite Nat2Z.inj_div,EU;reflexivity).
 assert (M2:S h mod 2=1) by (apply Nat2Z.inj;rewrite Nat2Z.inj_mod,EU;exact T7).
 destruct (lin3xt3_floor.second_lowA20 k h K (lin3ya0_z_w48_c_w11_tests.safe_test k 0 h (U2-1)%Z X K EX ltac:(lia) T1)
   (lin3ya3_z_xt7_rows.over20_test k 0 (S h) (S h/2) _ _ X K EX EU E2 Hf T2) (lin3ya0_z_xe6_ap.underA_test k 0 (S h) (S h/2) _ _ X K EX EU E2 Hf T3))
   as (Hx & Toll & Cap & Wx & Ok). specialize (Ok M2).
 assert (Q:4<=S h/2) by (apply Nat.div_le_lower_bound;lia).
 pose proof (lin3w48_c_w18_low.half_odd _ M2) as Half. pose proof (lin3w11_rows.half_le (S (S h))) as Hf2.
 assert (E3:Z.of_nat (S (S h)/2)=((U2+1)/2)%Z) by (rewrite Nat2Z.inj_div;f_equal;lia).
 pose proof (lin3w11_rows.row_second k K) as R.
 assert (Back:wideMarker d r (S x)+2<=S x/2).
 { unfold x. rewrite Hx. apply (lin3w11_rows.row_back k 0 _ _ (S (S h)) (S (S h)/2-2) K R);[lia|].
   exact (lin3ya0_z_w48_c_w11_tests.high_test k 0 (S (S h)) (S (S h)/2-2) (U2+1)%Z ((U2+1)/2-2)%Z X K EX ltac:(lia) ltac:(rewrite <-E3;lia) ltac:(lia) T5). }
 split;[unfold x;rewrite Hx;exact EU|]. split;[exact Toll|]. split;[exact Ok|]. split;[unfold x;rewrite Hx;exact M2|]. split.
 { intros _. fold x. split;[unfold x;rewrite Hx;exact Cap|]. intros _. left. fold d r x.
   assert (Hs:S x/2=S (x/2)) by (apply lin3w48_c_w18_low.half_odd;unfold x;rewrite Hx;exact M2). rewrite <-Hs. exact Back. }
 split;[unfold x;rewrite Hx;clear -EU EF T8;lia|]. split;[unfold x;rewrite Hx;clear -EU T9;lia|]. split.
 { unfold x. rewrite Hx. apply (lin3w11_rows.row_paid k 0 _ _ (S (S h)) K R).
   exact (lin3ya0_z_w48_c_w11_tests.high_test k 0 (S (S h)) (S (S h)/2) (U2+1)%Z ((U2+1)/2)%Z X K EX ltac:(lia) E3 Hf2 T4). }
 split;[exact Back|].
 apply (lin3w11_rows.row_wide k 0 _ _ (finalK k) K R);[clear -EU EF T8 T9;lia|].
 exact (lin3ya0_z_w48_c_w11_tests.zero_test k 0 (finalK k) F X K EX EF T6).
Qed.
Definition odd20F k (X F U2:Z) : bool := let e:=lin3ya0_z_w48_fast.direct k X 0 in
 if (U2 mod 2=?1)%Z then if (U2+1<=?F)%Z then if (2*(8*Z.of_nat k+64)<=?U2)%Z then if lin3ya0_z_w48_fast.safeE e (U2-1) X then if over20E e U2 (U2/2) X then
 if lin3ya0_z_xe6_ap.underAE e U2 (U2/2) X then if lin3ya0_z_w48_fast.highE e (U2+1) ((U2+1)/2) X then if lin3ya0_z_w48_fast.highE e (U2+1) ((U2+1)/2-2) X then lin3ya0_z_w48_fast.zeroE e F X
 else false else false else false else false else false else false else false else false.
Lemma odd20_eq k X F U2 : odd20F k X F U2=odd20T k X F U2.
Proof.
 unfold odd20F,odd20T. cbv zeta. rewrite lin3ya0_z_w48_fast.safe_e,over20_e,lin3ya0_z_xe6_ap.underA_e,!lin3ya0_z_w48_fast.high_e,lin3ya0_z_w48_fast.zero_e.
 generalize (U2 mod 2=?1)%Z (U2+1<=?F)%Z (2*(8*Z.of_nat k+64)<=?U2)%Z (lin3ya0_z_w48_c_w11_tests.safeT k 0 (U2-1) X) (lin3ya3_z_xt7_rows.over20T k 0 U2 (U2/2) X) (lin3ya0_z_xe6_ap.underAT k 0 U2 (U2/2) X)
  (lin3ya0_z_w48_c_w11_tests.highT k 0 (U2+1) ((U2+1)/2) X) (lin3ya0_z_w48_c_w11_tests.highT k 0 (U2+1) ((U2+1)/2-2) X) (lin3ya0_z_w48_c_w11_tests.zeroT k 0 F X).
 intros [] [] [] [] [] [] [] [] [];reflexivity.
Qed.
End WidthS.
