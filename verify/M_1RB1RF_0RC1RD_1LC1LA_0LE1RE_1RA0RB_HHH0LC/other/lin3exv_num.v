From L3 Require lin3exv_law lin3exv_rows lin3exv_edge lin3exv_dates.
From L3 Require lin3xi2_num.
From L3 Require lin3xi2_spent lin3w48_c_w17_two lin3w48_c_w18_two lin3w48_c_w12_level lin3w48_c_w17_rest lin3w48_fast lin3w12_guards lin3w12_rowg lin3i48_shape lin3i49_final lin3e572_real lin3e572_depth lin3f10_guard lin3f27_link lin3e11_dom lin3e227_upper lin3e27_geo lin3e305_room lin3e309_factors lin3e318_ratio lin3e38_lvl lin3e39_inst lin3e40_l3 lin3e40_w4 lin3e41_tow lin3e437_six lin3e554_source lin3e555_order lin3e566_law lin3e570_row lin3e573_order lin3e596_price lin3e653_find lin3e653_start lin3e659_bound lin3e772_index lin3e774_residue lin3e786_switch lin3e786_test lin3e83_law lin3e9_unit lin3h78_wide lin3i23_rows lin3i43_cut lin3w07_sharp lin3w11_mass lin3w11_rows lin3w48_c_w11_tests lin3w48_pow.
From L3 Require Import lin3e786_test.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e38_lvl lin3e41_tow lin3e227_upper lin3e573_order lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e555_order.
Local Open Scope nat_scope.
Local Opaque lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e653_find.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e40_l3 lin3e437_six lin3e554_source lin3e653_start lin3e570_row.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e11_dom lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e227_upper lin3e786_switch lin3e83_law.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3e659_bound lin3e653_find.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3e570_row lin3e659_bound lin3e566_law lin3e40_w4 lin3e653_find lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker valueAt rowPrice tollL rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3e318_ratio lin3e555_order lin3e573_order lin3e653_find lin3e38_lvl lin3e40_w4 lin3e305_room lin3e309_factors lin3i23_rows lin3e566_law lin3w11_mass lin3w11_rows lin3w48_c_w11_tests lin3w48_pow.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation AP := lin3e9_unit.AP.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Opaque lamT kapT lin3e549_second.basePrice base_power thirdBase KU KL unitR cR tollL Z.pow.
Local Transparent cR base_power.
Local Opaque cR base_power.
Local Open Scope nat_scope.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation freeAt := lin3w12_guards.freeAt.
Local Notation frontOf := lin3w12_rowg.frontOf.
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
(* lin3exv_num (work/lin3exv/gen.py): ZEROROWT WITHOUT ITS IMPLIED CONJUNCTS.  Of the ten conjuncts of lin3xi2_num.zeroRowT, four follow from the others or from the root date:
     highT (U+1) (U+1)/2 and highT (U+1) ((U+1)/2-2)  from over3T (lin3exv_dates.after_paid);   zeroT (M-1)  from the root date alone (ordinary_final);   underT  from cap5T (5.5 < 5.86). *)
Definition zeroRowS k (U M X:Z) : bool :=
 (safeT k 0 (U-1) X && lin3w48_c_w18_two.over3T k 0 U (U/2) X && lin3xi2_num.cap5T k 0 U (U/2) X && (U mod 4=?0) && (U+2<=?M) && (2*(16*Z.of_nat k+80)<=?U))%Z%bool.
Theorem zero_row_weaker k U M X : lin3xi2_num.zeroRowT k U M X=true -> zeroRowS k U M X=true.
Proof.
 unfold lin3xi2_num.zeroRowT,zeroRowS. repeat rewrite Bool.andb_true_iff. tauto.
Qed.
Local Open Scope Z_scope.
Lemma cap_under k j u i U I X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> lin3xi2_num.cap5T k j U I X=true -> lin3w48_c_w17_two.underN k j u i.
Proof.
 intros K EX EU EI L T. unfold lin3xi2_num.cap5T in T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0.
 pose proof (KU_nn k j ltac:(lia) (lin3w07_sharp.base_big k K)) as K0. pose proof (gain_nn (lamT (S j)) u i (lamT_ge (S j))) as G0.
 pose proof (Z.mul_nonneg_nonneg _ _ G0 K0) as GK.
 assert (N:2*(gainAt (lamT (S j)) u i*KU k j)<=11*topN k j).
 { apply (leS_bounds _ _ _ _ (mulU_ok 2 _ _ _ ltac:(lia) GK (lit_ub 2 0 ltac:(lia) ltac:(lia))
   (mulU_ok _ _ _ _ G0 K0 (gU_ok j u i U I L EU EI) (kU_ok k j K)))
   (mulD_ok _ _ _ _ (lit_lb 11 0 ltac:(lia) ltac:(lia)) (topD_ok k j X X0 EX)) T). }
 unfold lin3w48_c_w17_two.underN. revert N GK. generalize (gainAt (lamT (S j)) u i*KU k j) (topN k j). clear. intros. lia.
Qed.
Local Open Scope nat_scope.
Theorem zero_facts_short k X F U : 7<=k -> pK k=X -> Z.of_nat (finalK k)=F -> zeroRowS k U (F+1) X=true ->
 Z.of_nat (horizonX k)=U /\ lin3xi2_spent.zeroTwo k /\ lin3e786_switch.secondToll k=false /\
 (15*chargeAt (dP (secondD k)) (rowPrice (secondD k) (initialUpper k) (horizonX k))<=352*4^Z.of_nat (dP (secondD k)))%Z.
Proof.
 intros K EX EF T. unfold zeroRowS in T. repeat rewrite Bool.andb_true_iff in T.
 destruct T as (((((T1 & T2) & TC) & T7) & T8) & T9).
 apply Z.eqb_eq in T7. apply Z.leb_le in T8. apply Z.leb_le in T9.
 assert (Eu:exists h,Z.of_nat (S h)=U) by (exists (Z.to_nat (U-1));lia). destruct Eu as (h & Eu).
 pose proof (row_second k K) as R. pose proof (half_le (S h)) as Hf.
 assert (E2:Z.of_nat (S h/2)=(U/2)%Z) by (rewrite Nat2Z.inj_div,Eu;reflexivity).
 assert (M2:S h mod 4=0) by (apply Nat2Z.inj;rewrite Nat2Z.inj_mod,Eu;exact T7).
 pose proof (cap_under k 0 (S h) (S h/2) _ _ X K EX Eu E2 Hf TC) as Un.
 pose proof (lin3w48_c_w18_two.over3_test k 0 (S h) (S h/2) _ _ X K EX Eu E2 Hf T2) as Ov.
 destruct (lin3w48_c_w18_two.second_low3 k h K (safe_test k 0 h (U-1)%Z X K EX ltac:(lia) T1) Ov Un) as (Hx & Toll & Cap & _ & _).
 destruct (lin3w48_c_w17_two.row_under k 0 _ _ (S h) (S h/2) K R Hf Un) as (Ch & _ & Tl).
 destruct (lin3exv_dates.after_paid k 0 _ _ (S h) K R (lin3xi2_spent.mod40 _ M2) ltac:(lia) (lin3w48_c_w18_two.row_over3 k 0 _ _ (S h) (S h/2) K R Hf Ov)) as (Pd & Mk).
 split;[rewrite Hx;exact Eu|]. unfold lin3xi2_spent.zeroTwo. cbv zeta. rewrite Hx.
 split;[|exact (conj Toll Ch)].
 split;[exact M2|]. split;[lia|]. split;[lia|]. split;[exact Tl|]. split;[exact Cap|]. split;[exact Pd|]. split;[exact Mk|].
 split;[|exact (lin3xi2_num.row_cap5 k 0 _ _ (S h) (S h/2) _ _ X K R EX Eu E2 Hf TC)].
 apply (lin3exv_dates.ordinary_final k _ _ K R). unfold lin3e668_law.finalCall in *.
 pose proof (Nat.Div0.mul_div_le (lin3e671_law.rootDate k-12) 4). lia.
Qed.
