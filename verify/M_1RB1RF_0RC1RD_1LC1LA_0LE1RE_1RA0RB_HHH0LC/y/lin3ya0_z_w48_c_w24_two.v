(* lin3ya0_z_w48_c_w24_two: lin3w48_c_w24_two, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3e227_upper lin3e27_geo lin3e305_room lin3e309_factors lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e41_tow lin3e437_six lin3e554_source lin3e555_order lin3e573_order lin3e653_start lin3e668_law lin3e671_law lin3e698_second lin3e786_switch lin3e786_test lin3e83_law lin3h78_wide lin3i43_cut lin3xs6_z_i43_cut lin3w07_sharp lin3w11_mass lin3w11_rows lin3w24_tight lin3xs6_z_w24_tight lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3w48_c_w18_two lin3ya0_z_w48_c_w18_two lin3w48_pow lin3ya0_z_w48_pow.
From L3 Require Import lin3e786_test.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e38_lvl lin3e41_tow lin3e227_upper lin3e573_order lin3e671_law.
Import ListNotations.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e555_order.
From L3 Require Import lin3e671_law.
From L3 Require Import lin3e668_law lin3e786_switch.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e227_upper lin3e671_law lin3e786_switch lin3e83_law.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch lin3e668_law.
From L3 Require Import lin3e653_start.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test.
From L3 Require Import lin3e40_w4 lin3e653_start.
From L3 Require Import lin3e555_order lin3e573_order lin3e38_lvl lin3e40_w4 lin3e305_room lin3e698_second lin3e309_factors lin3w11_mass lin3w11_rows lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3w48_pow lin3ya0_z_w48_pow.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3w48_c_w24_two.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lam2.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt lin3e659_bound.wideMarker.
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
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker valueAt lin3e570_row.rowPrice tollL lin3e570_row.rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Opaque lamT lin3e549_second.basePrice base_power lin3e566_law.thirdBase KU KL unitR cR tollL Z.pow kapT.
Local Transparent lin3e570_row.rowPrice.
Definition tollT (k j:nat) (U I X:Z) : bool := (0<=?X) && leS (mulU (32771,0) (topU j X)) (mulD (3072,0) (mulD (gD j U I) (kL k j))).
Local Transparent cR base_power.
Theorem toll_test k j u i U I X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> tollT k j U I X=true -> tollN k j u i.
Proof.
 intros K EX EU EI L T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0. unfold tollN.
 assert (N:0<=lamT (S j)*cR j*base_power k).
 { apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[apply lam0|apply p2n]|apply p2n]. }
 apply (leS_bounds _ _ _ _ (mulU_ok 32771 _ _ _ ltac:(lia) N (lit_ub 32771 0 ltac:(lia) ltac:(lia)) (topU_ok k j X X0 EX))
   (mulD_ok 3072 _ _ _ (lit_lb 3072 0 ltac:(lia) ltac:(lia)) (mulD_ok _ _ _ _ (gD_ok j u i U I L EU EI) (kL_ok k j K))) T).
Qed.
Definition paidT k (X F U2:Z) : bool :=
 (safeT k 0 (U2-1) X && tollT k 0 U2 (U2/2) X && zeroT k 0 F X && (9<=?U2) && (U2+4<=?F))%Z%bool.
Local Opaque safeT zeroT tollT.
Theorem paid_facts k X F U2 : (7<=k)%nat -> pK k=X -> Z.of_nat (finalK k)=F -> paidT k X F U2=true ->
 Z.of_nat (horizonX k)=U2 /\ lin3e786_switch.secondToll k=true /\ lin3e786_test.secondOK k=true /\
 (5<=S (finalK k-horizonX k))%nat /\ lin3w24_tight.endsPaid k (lin3e671_law.rootDate k).
Proof.
 intros K EX EF T. unfold paidT in T. repeat rewrite Bool.andb_true_iff in T. destruct T as ((((T1 & T2) & T3) & T4) & T5).
 apply Z.leb_le in T4. apply Z.leb_le in T5.
 assert (Eh:exists h,Z.of_nat (S h)=U2) by (exists (Z.to_nat (U2-1));lia). destruct Eh as (h & EU).
 pose proof (half_le (S h)) as Hf.
 assert (E2:Z.of_nat (S h/2)=(U2/2)%Z) by (rewrite Nat2Z.inj_div,EU;reflexivity).
 destruct (paid_low k h K (safe_test k 0 h (U2-1)%Z X K EX ltac:(lia) T1) (toll_test k 0 (S h) (S h/2) _ _ X K EX EU E2 Hf T2)) as (Hx & Toll & Ok & Pd).
 assert (Hf2:(2<=S h/2)%nat) by (apply Nat.div_le_lower_bound;lia).
 split;[rewrite Hx;exact EU|]. split;[exact Toll|]. split;[exact Ok|]. split;[rewrite Hx;clear -EU EF T5;lia|].
 unfold lin3w24_tight.endsPaid. cbv zeta. rewrite Hx. split;[exact Hf2|]. split;[exact Pd|].
 exact (row_zero k 0 _ _ (finalK k) K (row_second k K) (zero_test k 0 (finalK k) F X K EX EF T3)).
Qed.
End WidthS.
