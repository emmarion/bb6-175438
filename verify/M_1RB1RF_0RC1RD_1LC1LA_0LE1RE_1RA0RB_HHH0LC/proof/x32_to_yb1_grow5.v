(* 1 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e38_to_e239_charge d0_to_e18_cycle e221_to_e308_gate e227_to_e373_lift e270_to_e615_leaf e445_to_i49_final e478_to_e478_gen
 e494_to_h10_route e623_to_w03_size e768_to_ya5_kstop ex4_to_xp0_read exv_to_exv_dates.
From L3 Require lin3e221_loop lin3e35_kap lin3h94_tail lin3xt6_route.
From L3 Require lin3e705_end.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3yb1_own.
(* The register behind the root and the rows above it. *)
Import lin3e221_loop lin3e223_place lin3e20_zone lin3e35_kap lin3e368_origin lin3h05_origin lin3xt6_route lin3xs4_stop.
Local Opaque lin3e671_law.rootDateO lin3e699_guard.lastTurnO P0K upperP.
(* The credit of the last call is at most fifteen contact widths.
   Calls are four dates apart and the first unpaid date is at most
   the last turn, which is below one part in thirty-five of P0K. *)
Lemma last_credit o n C : let k:=level n in C<=lin3e699_guard.lastTurnO o k ->
 lin3e565_tail.thirdLength C*(Pnx (upperP k)+4)<=15*lin3e38_lvl.PL k (2+n).
Proof.
 intros k Late. assert (K:k=n+4) by (unfold k,level;lia). pose proof (lin3e700_space.turn_room o k ltac:(lia)) as Room.
 destruct (lin3v05_band.level_prices k n K) as (D & _ & _ & T & _). cbv zeta in D,T. set (F:=4^(2+n)) in *.
 assert (B:4*lin3e565_tail.thirdLength C<=C).
 { unfold lin3e565_tail.thirdLength. pose proof (Nat.Div0.mul_div_le (C-9) 4). lia. }
 set (m:=lin3e565_tail.thirdLength C) in *.
 assert (A:20*m<=18*F) by lia.
 assert (W:18*(Pnx (upperP k)+4)<=300*PK k) by (change (upperP k) with (Pnx (PK k));unfold Pnx,PK;lia).
 pose proof (Nat.mul_le_mono_r _ _ (Pnx (upperP k)+4) A) as X.
 pose proof (Nat.mul_le_mono_l _ _ F W) as Y. clear - T X Y. nia.
Qed.
Local Opaque lin3e565_tail.thirdLength.
(* The rows above the root spend no more than the credit of the first
   unpaid date C, and the root adds its own passes after that date. The
   route bounds the register. Neither the origin nor the route matters
   otherwise. *)
Theorem route_room {c} o n (RT:Route c o (S n)) j :
 let k:=level n in let P:=upperP k in let T:=lin3e38_lvl.PL k (2+n) in
 let q:=lin3e699_guard.lastTurnO o k in let C:=lin3e653_start.stopAt o k q 0 in
 let w:=widthAt RT j in let credit:=lin3e565_tail.thirdLength C*(Pnx P+4) in
 let most:=w+((S j-C)*(P+3)+C/2+3*P+10)+(credit-10*(T+4)) in
 q<=j<=S q ->
 T+P+7<=w /\ lin3v19_hbot.baseH k T<=w+(S j-C)*(P+3)+C/2 /\ most+5<=13*T /\ most+9<=lin3e714_train.limit P.
Proof.
 intros k P T q C w credit most J. subst most. assert (K:k=n+4) by (unfold k,level;lia).
 pose proof (proj1 (lin3xw9_base.root_dates o k ltac:(lia))) as Late0. destruct (lin3e653_start.root_stop o k q ltac:(lia) Late0) as ((A0 & A1) & A4).
 assert (Late:C<=q) by exact (proj1 (lin3e653_start.stop_spec o k q 0)). fold C in A0,A1,A4.
 assert (Lim:48*T<=lin3e714_train.limit P) by exact (lin3v05_step.limit_top k n K).
 assert (Credit:credit<=15*T) by exact (last_credit o n C Late).
 destruct (lin3w11_size.visits o n j J) as (Q4 & V & (N0 & N1) & N4). fold k q in N0,N1,N4. set (A:=lin3e671_law.rootDateO o k) in *.
 set (u:=lin3e705_end.turnsLeftO o (S n) (pairsO o j)) in *.
 assert (N:2*4^(2+n)+1<=u+4*(S j-C)<=3*4^(2+n)) by (clear - N0 N1 N4 A0 A1 A4 J Late;destruct (Nat.eq_dec C (S A)) as [E|E];[specialize (A4 E);specialize (N4 A4)|];lia).
 pose proof (Nat.le_trans _ _ _ (proj2 (lin3h70_root.origin_age o k ltac:(lia))) A0 : 50<=C) as C50.
 assert (Start:origin o<=1) by (destruct o;cbn;lia).
 assert (W:u*(PK k+3)+(PK k+3)+(S j-C)<=w<=u*(PK k+3)+8*4^(2+n)+16*(PK k+3)+60).
 { pose proof (rt_size RT) as Size. pose proof (proj1 (rt_band RT)) as Wide. pose proof (seed_small o (S n)) as Tag. change (S (S n)+2) with k in Size,Wide.
   unfold w,widthAt,exitW,lin3e227_relay.twoExtra,countO. change (S (S n)+2) with k. fold u. clear - Size Wide Tag J Start Q4 C50 Late. lia. }
 destruct (lin3v05_band.level_prices k n K) as (D & _ & _ & LT & HT & _ & _ & Deep). fold T in LT,HT.
 assert (F16:16<=4^(2+n)) by exact (Nat.pow_le_mono_r 4 2 (2+n) ltac:(lia) ltac:(lia)).
 destruct (lin3w11_size.cost (4^(2+n)) (PK k+3) T P C (S j-C) u w F16 ltac:(unfold PK;lia) ltac:(change P with (Pnx (PK k));unfold Pnx;lia)
   ltac:(rewrite Nat.add_sub;exact LT) HT ltac:(clear - Late J Q4;lia) V N W) as (Low & Gain & Top).
 pose proof (Nat.Div0.div_le_upper_bound C 2 C ltac:(lia)) as Half.
 assert (PQ:P=8*P0K k+16) by (change P with (Pnx (PK k));unfold Pnx,PK;lia). unfold lin3v19_hbot.baseH.
 set (step:=(S j-C)*(P+3)) in *. clearbody w credit step T. clear - Low Gain Top Deep Lim Credit Half PQ. lia.
Qed.
End lin3yb1_own.
