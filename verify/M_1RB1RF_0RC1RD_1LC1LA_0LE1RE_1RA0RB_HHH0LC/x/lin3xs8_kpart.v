From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e223_place lin3e257_measured lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e695_law lin3e696_last lin3e696_law lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e83_law lin3e9_unit lin3ex4_head lin3ex4_kid lin3ex4_ohead lin3ex4_ostop lin3ex4_wide lin3f01_site lin3f03_guard lin3f18_sweep lin3f27_link lin3i22_rear lin3r_rules lin3v05_end lin3v15_empty lin3v18_second lin3v19_floor lin3v19_hbot lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3v23_unpaid lin3w07_pair lin3w23_marker lin3w37_chain lin3w37_stop lin3w41_band lin3w41_head lin3w43_face lin3w48_c_w12_level lin3w48_c_w14_facts lin3w48_c_w37_level lin3w48_c_w41_level lin3w48_fast lin3w56_head lin3x04_dec lin3x04_heads lin3x04_stop lin3x05_case lin3x05_child lin3x05_guard lin3x05_law lin3x05_site lin3x32_frame lin3x52_root lin3x92_level lin3xe9_child lin3xe9_kid lin3xh1_contact lin3xh1_root lin3xj5_kid lin3xk0_kid lin3xs4_kstep lin3xs4_ostop lin3xs4_two lin3y03_kid lin3y03_num.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3y03_gap lin3y03_level lin3w48_fast.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation pK := lin3e83_law.pK.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation childT := lin3w48_c_w14_facts.childT.
Local Notation childOutR := lin3v23_chain.childOutR.
Local Notation handOKR := lin3v23_low.handOKR.
Local Notation resOf := lin3v19_floor.resOf.
Local Notation upperP := lin3e223_place.upperP.
Local Notation secondD := lin3e437_six.secondD.
Local Notation initialUpper := lin3e554_source.initialUpper.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation botMg := lin3f27_link.botMg.
Local Notation botFront := lin3f27_link.botFront.
Local Notation rootFirst := lin3e695_law.rootFirst.
Local Notation rootCase := lin3e696_law.rootCase.
Local Notation seedGap := lin3f18_sweep.seedGap.
Local Notation tailRel := (list lin3b2_rle.run->nat->nat->nat->N->list lin3b2_rle.run->Prop).
Local Notation vK k := (lin3e729_caller.returnFields (secondD k) (initialUpper k) (horizonX k)).
Local Notation lastMark k u := (wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) u).
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Notation entryPrices k z := (lin3e785_join.entryPrices k z lin3e756_wide.Inner).
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
From L3 Require Import lin3ex4_kid.
From L3 Require lin3xs4_kid lin3xs9_kid lin3xs9_part lin3xs8_kstop lin3xs8_kfirst lin3xs8_test lin3xs8_band lin3xf5_kid lin3xe9_kid lin3w41_level lin3w48_c_w41_level.
Local Open Scope nat_scope.
(* lin3xs8_kpart: CHILD route (0 mod 4) of the full MergeFour merge (75/11 < R <= 160, marker 0 gone at S q) as STOP parts of the product: lin3xs4_kid.KidStop (free root), KidStopO (occupied root),
   lin3xs9_kid.StopAny (First root, saved gap or not).  Level a variable; tests lin3xs8_test.fullT, lin3xf5_kid.overT, lin3x92_level.tollT.  Not a statement that the machine never halts. *)
Section Kid.
Variables (n z:nat) (Q:Z).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Hypothesis Ek : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis Pk : (64<=pK k)%Z.
Hypothesis F : lin3xs8_test.fullT k Q=true.
Hypothesis Cq : C<q.
Hypothesis Big : 2*(8*k+64)<=C.
Lemma band : Z.of_nat q=Q /\ lin3xs8_band.fullFour k q.
Proof. exact (lin3xs8_test.full_ok k Q ltac:(clear -Ek;lia) F). Qed.
Lemma gone : lin3xf5_kid.overT k Q=true -> (lin3e9_unit.AP (lin3e223_place.upperP k)<lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (S q) 0)%Z.
Proof. intro A. pose proof (proj1 band) as VQ. exact (lin3xf5_kid.over_ok k Q ltac:(clear -Ek;lia) Pk ltac:(clear - VQ Cq;lia) VQ A). Qed.
Theorem kid_full_free : lin3xf5_kid.overT k Q=true -> rootCase k C -> seedGap k -> lin3xs4_kid.KidStop n (hhOf Lift q) (cbOf Lift (PK k)).
Proof.
 intros A RC Sg. destruct band as (VQ & W). split;[exact (lin3xs4_kid.sizes_of n Lift ltac:(clear -Ek;lia))|]. destruct (lin3w48_c_w41_level.lift_sides n z Ek) as (Rm & U4).
 exists (lin3w37_stop.wideTail n). split;[exact (lin3xs8_kstop.full_kid_site n z Ek K4 W Rm Cq)|exact (lin3xs8_kstop.full_kid_stop n z Ek K4 Pk W (gone A) Rm U4 Cq Big RC Sg)].
Qed.
Theorem kid_full_occ : lin3xf5_kid.overT k Q=true -> C mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3xs4_kid.KidStopO n (hhOf Lift q) (cbOf Lift (PK k)).
Proof.
 intros A Odd Ca Og. destruct band as (VQ & W). split;[exact (lin3xs4_kid.sizes_of n Lift ltac:(clear -Ek;lia))|]. destruct (lin3w48_c_w41_level.lift_sides n z Ek) as (Rm & U4).
 exists (lin3ex4_ostop.occTail n). split;[exact (lin3xs8_kstop.full_occ_site n z Ek K4 W Rm Cq)|exact (lin3xs8_kstop.full_occ_stop n z Ek K4 Pk W (gone A) Rm U4 Cq Big Odd Ca Og)].
Qed.
Theorem kid_full_first : lin3x92_level.tollT k Q=true -> rootFirst k C -> lin3xs9_kid.StopAny n (hhOf Lift q) (cbOf Lift (PK k)).
Proof.
 intros A Fi. destruct band as (VQ & W). split;[exact (lin3xs4_kid.sizes_of n Lift ltac:(clear -Ek;lia))|]. destruct (lin3w48_c_w41_level.lift_sides n z Ek) as (Rm & U4).
 exists (lin3w37_stop.wideTail n). split;[exact (lin3xs8_kstop.full_kid_site n z Ek K4 W Rm Cq)|].
 exact (lin3xs8_kfirst.full_stop_any n z Ek K4 Pk W (lin3xe9_kid.toll_ok k Q ltac:(clear -Ek;lia) ltac:(clear - VQ Cq;lia) VQ A) Rm U4 Cq Big Fi).
Qed.
End Kid.
