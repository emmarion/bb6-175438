(* 3 former files, each a module of its old name. *)
From Coq Require Arith Bool Lia List NArith ZArith.
From BusyCoq Require BB62 ES_v3 Helper Individual62 TM.
From L3 Require Import b2_to_s3_walk c5_to_f84_kind d0_to_e18_cycle e109_to_e112_i4 e112_to_e216_room e122_to_i44_rear e131_to_f79_base
 e134_to_i06_rear e209_to_zq_tail e221_to_e308_gate e237_to_xx0_contact e242_to_f44_endv e306_to_e534_residue e311_to_e525_entry e331_to_e709_stage
 e39_to_w48_pow e445_to_i49_final e478_to_e478_gen e495_to_e498_short e52_to_e52_e2 e556_to_i44_tape e573_to_e601_four e724_to_xv5_poly e74_to_e96_ind
 e93_to_e191_boundary f10_to_f10_stage f80_to_zh8_top h95_to_xx3_read h96_to_xt6_three xy6_size_to_step zl4_clock_to_clock.
From L3 Require lin3zl4_row.
Import List.ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3zl4_second.
(* Level 4, the second row at its tenth visit and the single row behind it, with the exact sizes. *)
(* Sizes of level 4. *)
Section J4_b2.
Import lin3zl4_child List Arith Lia ZArith NArith Individual62 ES_v3 ListNotations lin3r_rules lin3b2_rle lin3e20_zone lin3e514_deficit lin3e437_six
 lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
Lemma big_limit P q : 1000<=P -> q<=16*P*1000 -> q<=lin3e714_train.limit P.
Proof. intros A B. unfold lin3e714_train.limit. rewrite Nat.pow_2_r. nia. Qed.
Lemma row4 : Z.of_nat (upstairs 4)=62760%Z.
Proof. rewrite lin3zl4_two.up4,N_nat_Z. reflexivity. Qed.
End J4_b2.
(* The size of the child when it stands behind the root gaps. *)
Section J4_r8.
(* unfolded first: vm_compute would also evaluate the proofs inside the route *)
Import lin3zl4_child lin3zl4_row List Arith Lia ZArith NArith Individual62 ES_v3 lin3r_rules lin3b2_rle lin3e20_zone.
Lemma exit_size : Z.of_nat (lin3xt6_three.outW kid0 27 106)=117795%Z.
Proof. unfold lin3xt6_three.outW,kid0,lin3xt6_route.kid_at. cbn [lin3xt6_route.rt_w]. vm_cast_no_check (eq_refl 117795%Z). Qed.
End J4_r8.
(* The child passes the root row and stands before the runs behind it. *)
Section J4_e1.
Import lin3zl4_child lin3zl4_row Arith List ZArith NArith Lia Individual62 ES_v3 lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e331_unit lin3e714_train
 lin3e93_sweep ListNotations lin3e223_place lin3e257_measured lin3e504_hist lin3f27_link.
Local Open Scope nat_scope.
Local Notation D4 := (lowD 4 3).
Local Notation R4 := (lin3e504_hist.due 4 0).
Local Notation P4 := (upperP 4).
Local Opaque upperP lowD lin3h15_e504_hist.due p4.
Theorem root_exact G a b B e q :
 lin3e720_land.slots 4 49=(25,G,a,b) -> 90*1000<=q<=150*1000 -> lin3e714_reserve.margin 18 (p4 P4) K1 1 q 3 e ->
 exists obj len e',lin3f79_base.StepOKL e obj len e' /\ frontAt 19 (Pnx P4) FV (q+2*P4+33) e' /\
  den (trailRuns (lin3e712_rest.previousGaps 4 49) (rear49 G a b B)) 0inf=obj (den B 0inf).
Proof.
 intros Sl Q M. pose proof size4 as Sz.
 pose proof (limit_big P4 (proj1 Sz)) as Lm.
 pose proof marks50 as [Len Tg]. change (dP D4) with P4 in Tg.
 destruct (gaps_front 18 P4 F1 _ q e ltac:(lia) ltac:(lia) Tg ltac:(lia) ltac:(rewrite Len;lia) M) as (e1 & V1 & M1).
 rewrite Len in M1. cbn [afterGaps gapAdj] in M1. rewrite Nat.sub_0_r in M1.
 pose proof (lin3f79_base.vtrainC_okL _ _ _ V1) as Run1.
 pose proof (proj2 (lin3e669_origin.bottom_ready 4 (le_n _))) as Fr.
 pose proof (lin3e695_base.root_lined 4 (le_n _)) as Fl.
 pose proof (lean_visit D4 R4 18 true 49 25 (q+12) e1) as H. cbv zeta in H. rewrite marker49 in H.
 change (dP D4) with P4 in H.
 assert (A3:q+12+P4+4+(25-12)<=lin3e714_train.limit P4) by (clear -Q Sz Lm;lia).
 destruct (H ltac:(clear;lia) ltac:(clear -Sz;lia) ltac:(clear;lia) plain_root Fr Fl keep49 marks49 between12 clear49 ltac:(clear;lia) ltac:(clear -Q;lia) A3 M1)
   as (o2 & l2 & e2 & Run2 & M2 & D2). clear H.
 set (w:=q+12+P4+3+(25-12)+1) in M2.
 destruct (lin3v10_slot.root_slots_one 4 49 (le_n _) over4 ltac:(lia) eq_refl) as (Bg & Ft).
 rewrite Sl in Bg,Ft.
 destruct (lin3ya4_miss1.slot_near 0 18 P4 (25,G,a,b) FV ltac:(lia)
   ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia)
   ltac:(lia) Bg Ft w e2 ltac:(unfold w,Pnx;lia) ltac:(unfold w;lia) (or_introl M2))
   as (o3 & l3 & e3 & Run3 & M3 & D3).
 assert (Gr:lin3ya4_miss1.slotG 0 P4 (25,G,a,b)=P4+4) by (destruct a,b;try discriminate Ft;reflexivity).
 rewrite Gr in M3.
 do 2 eexists. exists e3. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run3))|].
 split;[replace (q+2*P4+33) with (w+(P4+4)) by (unfold w;lia);exact M3|].
 unfold lin3e712_rest.previousGaps. rewrite marker49.
 assert (DD:den (rear49 G a b B) 0inf=o2 (o3 (den B 0inf))).
 { rewrite <-(D3 B). exact (D2 (lin3e729_slots.slotRuns P4 (25,G,a,b) B)). }
 rewrite trailRuns_den,markers. cbv beta. rewrite DD. reflexivity.
Qed.
Lemma root_size : Z.of_nat P4=15688%Z.
Proof. pose proof row4. unfold lin3e514_deficit.upstairs,Pnx in *. lia. Qed.
End J4_e1.
End lin3zl4_second.

Module lin3zl4_leave.
(* The last train and the size of the right end after level 4. *)
Section J4_e4.
Import lin3zl4_child lin3zl4_row lin3zl4_second lin3zl4_clock List Arith Lia ZArith NArith Individual62 ES_v3 lin3r_rules lin3b2_rle lin3e20_zone
 lin3e93_sweep lin3e107_cfold.
Local Opaque p4.
Theorem clock_tail B c : lin3e786_clock.arrived 0 49 B c -> exists g R dst e q obj len,
 c -[tm]->+ dst /\
 lin3f02_child.atChild 1 (lin3e705_end.tailSeed 1+1) (childLead g) (childRuns g R) dst /\
 lin3f79_base.StepOKL (lin3e112_join.scE 1) obj len e /\ lin3f27_link.frontAt 19 (Pnx (lin3e223_place.upperP 4)) lin3f27_link.FV q e /\ Z.of_nat q=149204%Z /\
 childTape g R=obj (den B 0inf).
Proof.
 intro J. destruct (clock_child B c J) as (G & a & b & g & R & dst & Sl & Run & (e & o1 & l1 & St1 & Q & Eq) & Ch).
 pose proof exit_size as X. pose proof root_size as Y.
 destruct (root_exact G a b B e (lin3xt6_three.outW kid0 27 106) Sl ltac:(clear - X;lia) Q) as (o2 & l2 & e2 & St2 & F & Dn).
 exists g,R,dst,e2,(lin3xt6_three.outW kid0 27 106+2*lin3e223_place.upperP 4+33). do 2 eexists.
 split;[exact Run|]. split;[exact Ch|]. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ St1 St2)|]. split;[exact F|].
 split;[revert X Y;generalize (lin3xt6_three.outW kid0 27 106),(lin3e223_place.upperP 4);clear;intros;lia|].
 exact (eq_trans Eq (f_equal o1 Dn)).
Qed.
End J4_e4.
End lin3zl4_leave.

Module lin3zl4_end.
(* The first child step starts at the opening of level 4. *)
(* Every suffix left by the two contacts gives a permitted opening. *)
Section J4_e5.
Import lin3zl4_child lin3zl4_second lin3zl4_leave lin3zl4_clock lin3xy6_step List Arith Lia ZArith NArith Individual62 ES_v3 ListNotations lin3r_rules lin3e20_zone
 lin3e626_kind lin3e714_train lin3f27_link lin3e514_deficit lin3e437_six lin3e93_sweep.
Local Open Scope nat_scope.
Definition firstLine k h y := lin3f83_class.kinds8 k h /\
 exists v, y=S v /\ (1010000<=Z.of_nat v<=1100000)%Z.
Definition opening4 := lin3e96_ind.swCfg 0 (lin3e96_ind.SwO (N.to_nat 63084) lin3e52_e2.e2_s lin3e52_e2.e2_n).
Let T := upstairs 4. Let C := Pnx T.
Theorem level4_crossed res : (Z.of_nat res+21<=1000000)%Z ->
 exists dst, opening4 -[tm]->+ dst /\ lin3f85_top.endStateM 1 firstLine res dst.
Proof.
 intro Us.
 destruct (join49_4c lin3zl4_row.over4 lin3zl4_child.walk4)
   as (R & w & c & Start & J & (kind & N & Ns & Sf & EN) & Contact).
 pose proof row4 as ET. fold T in ET.
 destruct (clock_tail (runsZ T w R) c J) as (g0 & Rr & dst & e & q & o1 & l1 & Run & Ch1 & S1 & F & Q & Eq).
 assert (OK:lin3f44_endv.farOKd kind KE)
   by (destruct kind as [o| | |];cbn [lin3f44_endv.farOKd];[exact (Ns o eq_refl)|discriminate|reflexivity|reflexivity]).
 assert (EC:C=4*T+8) by reflexivity.
 set (yhi:=q+5+3*T+C+13).
 assert (TG:lin3f31_ten.tenGuard1 19 T w q q yhi FV).
 { split;[exact Contact|]. fold C. unfold yhi.
   split;[unfold lin3f10_guard.rOK;lia|]. split;[unfold lin3f10_guard.rOK;lia|].
   split;[lia|]. split;[lia|]. split;[change (0+(T+40)+2<=q+5);lia|].
   split;[apply big_limit;lia|]. split;[apply big_limit;lia|lia]. }
 assert (N128:128<=N) by (clear - EN;lia).
 assert (NP:N+2<=PEof C) by (clear -ET EC EN;unfold PEof;lia).
 assert (Lim:yhi+N+5<=limit N) by (apply big_limit;unfold yhi;lia).
 set (h:=q+5+3*T+lin3f80_f74_low.pairGain 0 FV+C+4).
 assert (Done:forall kd hd y,lin3f83_kind.endKind kind 0 kd hd ->
   h+N+2<=y<=h+N+8 -> (kind=DeathTrain -> y=h+N+5) ->
   3*lin3e112_cls.qE 1+24<=y /\ res+21<=y /\ PEof C<=y+9 /\ firstLine kd hd y).
 { intros kd hd y EK Sz _. unfold h in Sz. cbn [lin3f80_f74_low.pairGain] in Sz.
   assert (Q1:3*lin3e112_cls.qE 1+24<=12*1000) by (rewrite lin3e112_i4.q1;lia).
   assert (W:(1010001<=Z.of_nat y<=1100000)%Z) by (clear -ET Q EN EC Sz;lia).
   split;[clear -Q1 W;lia|]. split;[clear -Us W;lia|]. split;[unfold PEof;clear -ET EC W;lia|].
   split;[exact (lin3f83_class.endKind_kinds8 kind kd hd EK)|].
   exists (y-1). clear - W. lia. }
 destruct (close_A 0 0 T w 19 q q yhi FV q e kind N R o1 l1 dst _ _ _ res firstLine
   eq_refl TG (conj (le_n _) (le_n _)) F Sf OK N128 NP Lim S1 Ch1 Eq eq_refl Done) as (c1 & Run1 & End).
 exists c1. exact (conj (progress_trans _ _ _ _ Start (progress_trans _ _ _ _ Run Run1)) End).
Qed.
End J4_e5.
End lin3zl4_end.
