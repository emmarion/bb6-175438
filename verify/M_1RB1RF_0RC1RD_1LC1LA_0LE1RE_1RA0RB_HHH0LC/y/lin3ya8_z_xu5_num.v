(* lin3ya8_z_xu5_num: lin3xu5_num over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3e257_measured lin3e35_kap lin3e41_tow lin3e671_law lin3e695_law lin3e696_law lin3e9_unit lin3f18_sweep lin3x05_child lin3x05_guard.
From L3 Require lin3e699_guard lin3e83_law lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e83_law lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level lin3xh0_reg lin3ya0_z_xh0_reg lin3ya8_z_xh0_reg.
From L3 Require lin3ya0_z_xp1_reg lin3ya8_z_xu5_kid lin3xs4_kid lin3ya8_z_xs4_kid lin3ya8_z_xs9_kid lin3ya8_z_xs9_part.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xu5_num.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Local Notation entry n0 z := (lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z)).
Theorem kid_one_parts n z Q : let k:=level n in let q:=lin3e699_guard.lastTurn k in let hh:=18+4*q in let cb:=lin3e35_kap.PK k+4 in
 k=z+7 -> k mod 4=0 -> (64<=lin3e83_law.pK k)%Z -> lin3ya0_z_xp1_reg.oneAnyT k Q=true -> Z.of_nat q=Q /\
 (lin3e696_law.rootCase k (lin3e671_law.rootDate k) -> lin3f18_sweep.seedGap k -> lin3ya8_z_xs4_kid.KidStop n hh cb) /\
 (lin3e671_law.rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k -> lin3ya8_z_xs4_kid.KidStopO n hh cb) /\
 (lin3e695_law.rootFirst k (lin3e671_law.rootDate k) -> lin3ya8_z_xs9_kid.StopAny n hh cb).
Proof.
 intros k q hh cb Ek K4 Pk T. assert (K:7<=k) by (clear - Ek;lia). destruct (lin3ya0_z_xp1_reg.one_any_ok k Q K T) as (V & St).
 split;[exact V|]. split;[exact (lin3ya8_z_xu5_kid.kid_one n z Ek K4 Pk St)|]. split;[exact (lin3ya8_z_xu5_kid.kid_one_occ n z Ek K4 Pk St)|].
 intro Fi. destruct (lin3ya8_z_xu5_kid.kid_one_first n z Ek K4 Pk St Fi) as (Law & Stop).
 split;[exact (lin3xs4_kid.sizes_of n lin3y03_num.One K)|]. eexists. split;[exact Law|exact (lin3ya8_z_xs9_part.stop_of_T n _ _ _ Stop)].
Qed.
End WidthS.
