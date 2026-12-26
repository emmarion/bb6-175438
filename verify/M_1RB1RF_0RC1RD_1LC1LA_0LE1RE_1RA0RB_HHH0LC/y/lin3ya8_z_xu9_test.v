(* lin3ya8_z_xu9_test: lin3xu9_test over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e223_place lin3e257_measured lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e696_law lin3e729_caller lin3e756_wide lin3e785_join lin3e83_law lin3e9_unit lin3f18_sweep lin3f27_link lin3i22_rear lin3v05_end lin3v19_floor lin3xs6_z_v23_chain lin3v23_low lin3w48_c_w14_facts lin3x05_child lin3x05_guard lin3y03_kid.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3ya0_z_y03_num lin3y03_gap lin3ya0_z_y03_gap lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3ex4_kid lin3xs6_z_ex4_kid lin3ya0_z_ex4_kid.
From L3 Require Import lin3xs4_kid lin3ya8_z_xs4_kid.
From L3 Require lin3ya8_z_xs9_kid lin3ya8_z_xs9_part lin3e787_visit lin3xu9_kid lin3ya8_z_xu9_kid lin3xu9_reg lin3xs6_z_x48_gstop lin3w02_s16gen.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xu9_test.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation pK := lin3e83_law.pK.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation childT := lin3w48_c_w14_facts.childT.
Local Notation childOutR := lin3xs6_z_v23_chain.childOutR.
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
Local Notation capped k := (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z.
Section Kid.
Variables n z:nat.
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Hypotheses (Ek:k=z+7) (K4:k mod 4=0) (Pk:(64<=pK k)%Z) (B:lin3xu9_reg.dropTwo k q).
Theorem drop_free : rootCase k (rootDate k) -> seedGap k -> KidStop n (hhOf Three q) (cbOf Three (PK k)).
Proof. intros RC Sg. split;[exact (sizes_of n Three ltac:(clear -Ek;lia))|]. eexists. exact (lin3ya8_z_xu9_kid.kid_drop n z Ek K4 Pk B RC Sg). Qed.
Theorem drop_occ : rootDate k mod 2=1 -> capped k -> lin3x05_child.occGap k -> KidStopO n (hhOf Three q) (cbOf Three (PK k)).
Proof. intros Od Ca Og. split;[exact (sizes_of n Three ltac:(clear -Ek;lia))|]. eexists. exact (lin3ya8_z_xu9_kid.kid_drop_occ n z Ek K4 Pk B Od Ca Og). Qed.
Theorem drop_first : rootFirst k (rootDate k) -> lin3ya8_z_xs9_kid.StopAny n (hhOf Three q) (cbOf Three (PK k)).
Proof.
 intro Fi. split;[exact (sizes_of n Three ltac:(clear -Ek;lia))|]. exists (fun U=>lin3xu9_kid.dropTail n (lin3e787_visit.lastRear k U)). split;[exact (lin3ya8_z_xu9_kid.kid_drop_site n z Ek K4 B)|].
 pose proof (lin3ya8_z_xu9_kid.kid_drop_first n z Ek K4 Pk B Fi) as Pass. unfold lin3ya8_z_xs9_part.stopAny. cbv zeta. intros U h a t g R Fb Td Pay. unfold lin3xs6_z_x48_gstop.childStopTG in Pass. cbv zeta in Pass.
 destruct (Pass U h a t g R Fb Td Pay) as (-> & Lt & e & y & obj & len & Run & Rw & Low & Up & I).
 split;[exact Lt|]. exists e,y,obj,len. split;[exact Run|]. split;[exact Rw|]. split;[exact Low|]. split;[exact Up|exact I].
Qed.
End Kid.
End WidthS.
