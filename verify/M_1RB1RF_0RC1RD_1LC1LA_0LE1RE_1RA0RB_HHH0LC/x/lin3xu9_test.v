From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xu9_two lin3b2_rle lin3e223_place lin3e257_measured lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e695_law lin3e696_last lin3e696_law lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e83_law lin3e9_unit lin3ex4_head lin3ex4_kid lin3ex4_ohead lin3ex4_ostop lin3ex4_wide lin3f01_site lin3f03_guard lin3f18_sweep lin3f27_link lin3i22_rear lin3r_rules lin3v05_end lin3v15_empty lin3v18_second lin3v19_floor lin3v19_hbot lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3v23_unpaid lin3w07_pair lin3w23_marker lin3w37_chain lin3w37_stop lin3w41_band lin3w41_head lin3w43_face lin3w48_c_w12_level lin3w48_c_w14_facts lin3w48_c_w37_level lin3w48_c_w41_level lin3w48_fast lin3w56_head lin3x04_dec lin3x04_heads lin3x04_stop lin3x05_case lin3x05_child lin3x05_guard lin3x05_law lin3x05_site lin3x32_frame lin3x52_root lin3x92_level lin3xe9_child lin3xe9_kid lin3xh1_contact lin3xh1_root lin3xj5_kid lin3xk0_kid lin3xs4_kstep lin3xs4_ostop lin3xs4_two lin3y03_kid lin3y03_num.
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
From L3 Require Import lin3xs4_kid.
From L3 Require lin3xs9_kid lin3xs9_part lin3e787_visit lin3xu9_kid lin3xu9_reg lin3x48_gstop lin3w02_s16gen lin3xs4_stop.
(* lin3xu9_test: THE NUMERIC TEST of the band 352 < 15 A/X <= 511.17 (MergeTwo and CrossTwo) on the pinch, the fold and the child (first LEVEL value, second the last turn), and the stop part it gives on each of them. *)
Definition dropK (k:nat) (Q:Z) : bool := (1<=?Q)%Z &&& leT k Q (19208*1021) 4091 &&& gtT k Q (75*1021) 11.
Lemma drop_num k Q : 7<=k -> (1<=Q)%Z -> leT k Q (19208*1021) 4091=true -> gtT k Q (75*1021) 11=true -> Z.of_nat (lastTurn k)=Q /\ lin3xu9_reg.dropTwo k (lastTurn k).
Proof.
 intros K Q1 A B. assert (X:(0<=lin3e83_law.pK k)%Z) by (rewrite scale_ok;exact (scale_nn k)).
 apply (le_ok k Q K Q1) in A;[|discriminate|discriminate]. apply (gt_ok k Q K Q1) in B;[|discriminate|discriminate|exact X].
 assert (W:lin3xu9_reg.dropTwo k (Z.to_nat Q)) by (unfold lin3xu9_reg.dropTwo;cbv zeta;split;[clear - A;lia|clear - B;lia]).
 assert (E:lastTurn k=Z.to_nat Q).
 { pose proof (lin3xu9_reg.drop_two_stop _ _ W) as S. rewrite (q_succ Q Q1) in S|-*. apply (lin3w02_s16gen.stop_turn k _ K);destruct S as [S|S];rewrite S;discriminate. }
 rewrite E. split;[exact (q_val Q Q1)|exact W].
Qed.
Theorem drop_ok k Q : 7<=k -> dropK k Q=true -> Z.of_nat (lastTurn k)=Q /\ lin3xu9_reg.dropTwo k (lastTurn k).
Proof. intros K H. unfold dropK in H. apply both in H. destruct H as (H & B). apply both in H. destruct H as (Q1 & A). apply Z.leb_le in Q1. exact (drop_num k Q K Q1 A B). Qed.
(* pinch and fold: the stop instance of the product form *)
Theorem drop_stop_ok n0 z Q : let n:=S n0 in let k:=level n in let q:=lastTurn k in k=z+7 -> 1<=z -> k mod 4=2 \/ k mod 4=3 -> dropK k Q=true -> Z.of_nat q=Q /\ lin3xs4_stop.StopOK n z (S q).
Proof.
 intros n k q Kz Z1 M H. destruct (drop_ok k Q ltac:(clear - Kz;lia) H) as (V & B). split;[exact V|].
 destruct M as [M|M];[exact (lin3xu9_reg.drop_stop_pinch n0 z Kz Z1 M B)|exact (lin3xu9_reg.drop_stop_fold n0 z Kz Z1 M B)].
Qed.
(* child: one stop, three kinds of root *)
Local Notation capped k := (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z.
Section Kid.
Variables n z:nat.
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Hypotheses (Ek:k=z+7) (K4:k mod 4=0) (Pk:(64<=pK k)%Z) (B:lin3xu9_reg.dropTwo k q).
Theorem drop_free : rootCase k (rootDate k) -> seedGap k -> KidStop n (hhOf Three q) (cbOf Three (PK k)).
Proof. intros RC Sg. split;[exact (sizes_of n Three ltac:(clear -Ek;lia))|]. eexists. exact (lin3xu9_kid.kid_drop n z Ek K4 Pk B RC Sg). Qed.
Theorem drop_occ : rootDate k mod 2=1 -> capped k -> lin3x05_child.occGap k -> KidStopO n (hhOf Three q) (cbOf Three (PK k)).
Proof. intros Od Ca Og. split;[exact (sizes_of n Three ltac:(clear -Ek;lia))|]. eexists. exact (lin3xu9_kid.kid_drop_occ n z Ek K4 Pk B Od Ca Og). Qed.
Theorem drop_first : rootFirst k (rootDate k) -> lin3xs9_kid.StopAny n (hhOf Three q) (cbOf Three (PK k)).
Proof.
 intro Fi. split;[exact (sizes_of n Three ltac:(clear -Ek;lia))|]. exists (fun U=>lin3xu9_kid.dropTail n (lin3e787_visit.lastRear k U)). split;[exact (lin3xu9_kid.kid_drop_site n z Ek K4 B)|].
 pose proof (lin3xu9_kid.kid_drop_first n z Ek K4 Pk B Fi) as Pass. unfold lin3xs9_part.stopAny. cbv zeta. intros U h a t g R Fb Td Pay. unfold lin3x48_gstop.childStopTG in Pass. cbv zeta in Pass.
 destruct (Pass U h a t g R Fb Td Pay) as (-> & Lt & e & y & obj & len & Run & Rw & Low & Up & I).
 split;[exact Lt|]. exists e,y,obj,len. split;[exact Run|]. split;[exact Rw|]. split;[exact Low|]. split;[exact Up|exact I].
Qed.
End Kid.
