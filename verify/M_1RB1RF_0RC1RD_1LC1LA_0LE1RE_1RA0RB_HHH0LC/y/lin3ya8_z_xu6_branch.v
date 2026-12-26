(* lin3ya8_z_xu6_branch: lin3xu6_branch over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3e257_measured lin3e35_kap lin3e41_tow lin3e671_law lin3e696_law lin3e9_unit lin3f18_sweep lin3x05_child lin3x05_guard lin3y03_kid.
From L3 Require lin3xm8_stop lin3e699_guard lin3e699_pin lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e83_law lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level lin3xh0_reg lin3ya0_z_xh0_reg lin3ya8_z_xh0_reg.
From L3 Require lin3ya0_z_xm8_reg lin3xu6_stop lin3ya8_z_xu6_kid lin3ya8_z_xs4_kid.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xu6_branch.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Definition leanCrossT (k:nat) (Q:Z) : bool := if lin3ya0_z_xm8_reg.twoLeanT k Q then true else stopT k FourLean Q.
Theorem lean_cross_ok k Q : 7<=k -> leanCrossT k Q=true -> Z.of_nat (lin3e699_guard.lastTurn k)=Q /\ (lin3xm8_stop.twoLeanP k \/ lin3xu6_stop.fourLeanP k).
Proof.
 intros K H. unfold leanCrossT in H. destruct (lin3ya0_z_xm8_reg.twoLeanT k Q) eqn:E.
 - destruct (lin3ya0_z_xm8_reg.two_lean_ok k Q K E) as (V & P). exact (conj V (or_introl P)).
 - destruct (stop_ok k FourLean Q K H) as (V & P). exact (conj V (or_intror P)).
Qed.
Local Notation entry n0 z := (lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z)).
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation PK := lin3e35_kap.PK.
Local Notation capped k := (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Theorem kid_two_all n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> lin3xm8_stop.twoLeanP k ->
 lin3e696_law.rootCase k (rootDate k) -> lin3f18_sweep.seedGap k -> lin3ya8_z_xs4_kid.KidStop n (lin3y03_kid.hhOf Two q) (lin3y03_kid.cbOf Two (PK k)).
Proof.
 intros k q Kz K4 Pk (Stop & Hi) RC Sg.
 destruct (Z_lt_le_dec (15*1021*lin3e699_pin.measured k (lastTurn k)) (4*2^pK k)) as [Lo|Lo].
 - exact (lin3ya8_z_xu6_kid.kid_two_part n z Kz K4 Pk (conj Stop (conj Lo Hi)) RC Sg).
 - exact (lin3ya8_z_xs4_kid.stop_plain n z Two Kz K4 Pk eq_refl (conj Stop (or_intror Lo)) ltac:(discriminate) RC Sg).
Qed.
Theorem kid_two_allO n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> lin3xm8_stop.twoLeanP k ->
 rootDate k mod 2=1 -> capped k -> lin3x05_child.occGap k -> lin3ya8_z_xs4_kid.KidStopO n (lin3y03_kid.hhOf Two q) (lin3y03_kid.cbOf Two (PK k)).
Proof.
 intros k q Kz K4 Pk (Stop & Hi) Odd Ca Og.
 destruct (Z_lt_le_dec (15*1021*lin3e699_pin.measured k (lastTurn k)) (4*2^pK k)) as [Lo|Lo].
 - exact (lin3ya8_z_xu6_kid.kid_two_partO n z Kz K4 Pk (conj Stop (conj Lo Hi)) Odd Ca Og).
 - exact (lin3ya8_z_xs4_kid.ostop_two n z Kz K4 Pk (conj Stop (or_intror Lo)) Odd Ca Og).
Qed.
Theorem kid_four_all n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> lin3xu6_stop.fourLeanP k ->
 lin3e696_law.rootCase k (rootDate k) -> lin3f18_sweep.seedGap k -> lin3ya8_z_xs4_kid.KidStop n (lin3y03_kid.hhOf Four q) (lin3y03_kid.cbOf Four (PK k)).
Proof.
 intros k q Kz K4 Pk (Stop & Hi) RC Sg.
 destruct (Z_lt_le_dec (15*256*1021*1021*lin3e699_pin.measured k (lastTurn k)) (4*2^pK k)) as [Lo|Lo].
 - exact (lin3ya8_z_xu6_kid.kid_four_part n z Kz K4 Pk (conj Stop (conj Lo Hi)) RC Sg).
 - exact (lin3ya8_z_xs4_kid.stop_plain n z Four Kz K4 Pk eq_refl (conj Stop (or_intror (four_low _ _ Lo))) ltac:(discriminate) RC Sg).
Qed.
Theorem kid_four_allO n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> lin3xu6_stop.fourLeanP k ->
 rootDate k mod 2=1 -> capped k -> lin3x05_child.occGap k -> lin3ya8_z_xs4_kid.KidStopO n (lin3y03_kid.hhOf Four q) (lin3y03_kid.cbOf Four (PK k)).
Proof.
 intros k q Kz K4 Pk (Stop & Hi) Odd Ca Og.
 destruct (Z_lt_le_dec (15*256*1021*1021*lin3e699_pin.measured k (lastTurn k)) (4*2^pK k)) as [Lo|Lo].
 - exact (lin3ya8_z_xu6_kid.kid_four_partO n z Kz K4 Pk (conj Stop (conj Lo Hi)) Odd Ca Og).
 - exact (lin3ya8_z_xs4_kid.ostop_plain n z Four Kz K4 Pk eq_refl (conj Stop (or_intror (four_low _ _ Lo))) Odd Ca Og).
Qed.
End WidthS.
