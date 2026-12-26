From L3 Require lin3e221_loop lin3e137_cnt lin3v05_front lin3e705_end lin3e705_gate lin3f01_site lin3w60_step lin3e709_walk lin3e699_guard lin3h94_tail lin3h05_origin lin3h92_meter lin3v20_room lin3x07_short lin3xs6_z_x07_four.
From L3 Require lin3ya3_z_xs4_stop lin3ya8_z_xu1_kid lin3ya3_z_xs4_line lin3ya7_exit lin3y03_kid lin3y03_num lin3e83_law lin3e35_kap.
From L3 Require lin3ya5_num lin3ya5_reg lin3ya5_kid.
From Coq Require Import Arith Lia ZArith Bool.
From L3 Require Import lin3e221_loop.
From L3 Require lin3ya5_lift lin3ya5_route lin3xw2_lift lin3xw2_quad lin3xw2_num lin3ya5_side lin3xw2_reg lin3xw2_kid lin3xx5_num lin3xx5_reg lin3xx5_kid.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation uS := lin3w60_step.uS.
Local Notation lastTurn := lin3e699_guard.lastTurn.
(* lin3xx5_side: THE STOP PARTS UNDER ONE HYPOTHESIS, lin3xx5_num.exactDrop (the band 11 a <= 75 Y, 5 Y < a; no strips).  lin3xw2_side through lin3xx5_reg / lin3xx5_kid. *)
Local Notation sideOf := lin3ya5_side.sideOf.
Theorem exact_stop n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 lin3xx5_num.exactDrop k (lastTurn k) -> lin3ya3_z_xs4_stop.StopOK n z (S (lastTurn k)).
Proof.
 intros n k Kz Z1 P64 Rt B. assert (K:7<=k) by (clear - Kz;lia). destruct Rt as [M|M].
 - exact (lin3xx5_reg.any_drop_pinch n0 z Kz Z1 P64 M B).
 - exact (lin3xx5_reg.any_drop_fold n0 z Kz Z1 P64 M B).
Qed.
Theorem exact_stop_kid n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=lin3e83_law.pK k)%Z ->
 lin3xx5_num.exactDrop k q -> lin3ya8_z_xu1_kid.StopM n (lin3y03_kid.hhOf lin3y03_num.Four q) (lin3y03_kid.cbOf lin3y03_num.Four (lin3e35_kap.PK k)).
Proof. intros k q Kz M P64 B. exact (lin3xx5_kid.any_kid n z Kz M P64 B). Qed.
