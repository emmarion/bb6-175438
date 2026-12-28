(* 3 former files, each a module of its old name. *)
From Coq Require Arith Bool Lia List NArith ZArith.
From BusyCoq Require BB62 ES_v3 Helper Individual62 TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle e109_to_e112_i4 e111_conv_to_int e112_to_e216_room e121_to_e202_path e122_to_i44_rear e131_to_f79_base
 e134_to_i06_rear e206_to_e618_low e209_to_zq_tail e20_to_xh4_ser e221_to_e308_gate e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf
 e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows e331_to_e709_stage e38_to_e239_charge e39_to_w48_pow e445_to_i49_final e450_to_xw2_fold
 e478_to_e478_gen e478_to_f03_fits e495_to_e498_short e52_to_e52_e2 e53_to_e231_rear e556_to_i44_tape e573_to_e601_four e724_to_xv5_poly e74_to_e96_ind
 e84_to_e734_frozen e93_to_e191_boundary f10_to_f10_stage f80_to_zh8_top h95_to_xx3_read h96_to_xt6_three zl4_clock_to_clock.
From L3 Require lin3zl4_row.
Import List.ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3zl4_second.
(* Level 4, the second row at its tenth visit and the single row behind it, with the exact sizes. *)
(* The size and residue bounds for the second row. *)
Section J4_b1.
Import Arith List ZArith NArith Lia Individual62 ES_v3 lin3e714_train lin3f27_link lin3e223_place lin3e27_geo lin3e39_inst lin3e40_l3 lin3b2_rle lin3e20_zone
 lin3e35_kap lin3e38_lvl lin3e41_tow lin3e437_six lin3e554_source lin3e514_deficit lin3e566_law ListNotations.
Local Open Scope nat_scope.
Lemma width_mass k : 4<=k -> (4*dM (secondD k)<=4^Z.of_nat (dP (secondD k)))%Z.
Proof. intro K. exact (lin3e288_class.max_width (secondD k) (lin3e41_fin.lvg3_T k ltac:(lia))). Qed.
(* the class of the row's line: every k>=4, given its two bounds *)
Lemma plain_at k : 4<=k -> (lo3K k<=initialUpper k)%Z -> (0<=vL lam3 (kap3K k) (initialUpper k))%Z -> lin3e725_tag.plainRow (secondD k) (initialUpper k).
Proof.
 intros K Low Pos. split.
 - split;[exact (lin3e41_fin.lvg3_T k ltac:(lia))|]. split;[exact (regPL k 2 ltac:(lia))|]. split;[|exact Low].
   unfold lin3e573_order.capital. rewrite scale3_here,offset3_here. exact Pos.
 - split.
   + change (Pnx (upperP k) mod 4=0). apply Nat.mod_divide;[lia|]. exists (upperP k+2). unfold Pnx. lia.
   + intro x. change ((lam3*x+kap3K k) mod 4=3)%Z.
     pose proof (lin3e41_fin.Hj9 k ltac:(lia)) as J.
     pose proof (lin3e40_w3.c3K_m4 k ltac:(lia)) as E. unfold lin3e39_inst.c3K in E. rewrite lin3e9_inv.mod_mZ_4 in E.
     exact (eq_trans (lin3e39_inst.class3_auto k 0 x ltac:(lia) ltac:(lia) ltac:(lia)) E).
Qed.
Lemma stable4 : lin3e628_ratio.stableSize lin3e626_kind.PlainB (N.to_nat 182725) (S (Pnx (dP (secondD 4)))).
Proof.
 assert (E:Z.of_nat (upstairs 4)=62760%Z) by (vm_compute;reflexivity).
 assert (B:Z.of_nat (N.to_nat 182725)=182725%Z) by (rewrite N_nat_Z;reflexivity).
 change (dP (secondD 4)) with (upstairs 4). revert E B. generalize (upstairs 4),(N.to_nat 182725). intros T p E B.
 split;[exact I|]. unfold Pnx. cbn [lin3e628_ratio.slack]. split;[|split];lia.
Qed.
End J4_b1.
(* Sizes of level 4, and the start of the child as a represented state. *)
Section J4_b2.
Import lin3zl4_child List Arith Lia ZArith NArith Individual62 ES_v3 ListNotations lin3r_rules lin3b2_rle lin3e20_zone lin3e514_deficit lin3e437_six
 lin3e554_source lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
Lemma big_limit P q : 1000<=P -> q<=16*P*1000 -> q<=lin3e714_train.limit P.
Proof. intros A B. unfold lin3e714_train.limit. rewrite Nat.pow_2_r. nia. Qed.
Lemma sizes1 : 3*lin3e112_cls.qE 1+24<=12*1000 /\ 20<=lin3e201_apply.t0 1 /\ 7*lin3e201_apply.t0 1+16<=30*1000.
Proof.
 rewrite lin3e112_i4.q1.
 assert (B:lin3e201_apply.t0 1=4*978+10) by (unfold lin3e201_apply.t0;rewrite lin3e84_seq.lp_S;reflexivity).
 rewrite B. lia.
Qed.
Lemma row4 : Z.of_nat (upstairs 4)=62760%Z.
Proof. vm_compute. reflexivity. Qed.
Lemma mid4 : Z.of_nat (N.to_nat 182725)=182725%Z.
Proof. rewrite N_nat_Z. reflexivity. Qed.
Lemma child_rep m Fb t g R c : lin3f02_child.atChild m Fb t g R c -> exists W G,Rep (lin3e112_join.scE m Fb) W G.
Proof. intros (s' & np & _ & _ & _ & _ & H & _). do 2 eexists. exact H. Qed.
End J4_b2.
(* The size of the child when it stands behind the root gaps. *)
Section J4_r8.
(* unfolded first: vm_compute would also evaluate the proofs inside the route *)
Import lin3zl4_child lin3zl4_row List Arith Lia ZArith NArith Individual62 ES_v3 lin3r_rules lin3b2_rle lin3e20_zone.
Lemma exit_size : Z.of_nat (lin3xt6_three.outW kid0 27 106)=117795%Z.
Proof. unfold lin3xt6_three.outW,kid0,lin3xt6_route.kid_at. cbn [lin3xt6_route.rt_w]. vm_cast_no_check (eq_refl 117795%Z). Qed.
Lemma rank49 : 90*1000<=lin3xt6_three.outW kid0 27 106<=150*1000.
Proof. pose proof exit_size as E. revert E. generalize (lin3xt6_three.outW kid0 27 106). clear. intros. lia. Qed.
End J4_r8.
(* The child passes the root row and stands before the runs behind it. *)
Section J4_e1.
Import lin3zl4_child lin3zl4_row Arith List ZArith NArith Lia Individual62 ES_v3 lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e331_unit lin3e714_train
 lin3e93_sweep ListNotations lin3e223_place lin3e257_measured lin3e504_hist lin3f27_link.
Local Open Scope nat_scope.
Local Notation D4 := (lowD 4 3).
Local Notation R4 := (lin3e504_hist.due 4 0).
Local Notation P4 := (upperP 4).
Local Opaque upperP lowD lin3h15_e504_hist.due p4 lin3e111_marg.BQ lin3e227_upper.tollL.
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
Proof. vm_compute. reflexivity. Qed.
End J4_e1.
End lin3zl4_second.

Module lin3zl4_leave.
(* The last train and the size of the right end after level 4. *)
(* When rho is even the rear becomes a train. *)
Section J4_e2.
Import lin3zl4_child lin3zl4_second List Arith Lia ZArith NArith Individual62 ES_v3 lin3r_rules lin3b2_rle lin3e20_zone lin3e93_sweep.
Local Opaque p4.
Lemma death_size p C rho : Nat.even rho=true -> 0<p ->
 lin3e626_kind.nextKind lin3e626_kind.PlainB rho=lin3e626_kind.DeathTrain /\ lin3e626_kind.nextSize lin3e626_kind.PlainB p (S C) rho=p+C+2.
Proof.
 intros E P. unfold lin3e626_kind.nextKind,lin3e626_kind.nextSize,lin3e292_choose.sizeAt,lin3e292_choose.heightAt,lin3e292_choose.widthAt,lin3e292_end.extent.
 rewrite E. cbn [negb]. split;[reflexivity|lia].
Qed.
End J4_e2.
Section J4_e4.
Import lin3zl4_child lin3zl4_row lin3zl4_second lin3zl4_clock List Arith Lia ZArith NArith Individual62 ES_v3 lin3r_rules lin3b2_rle lin3e20_zone
 lin3e93_sweep lin3e107_cfold.
Local Opaque p4.
Theorem clock_tail B c : joinAt 0 48 B c -> exists G a b g R dst e q obj len,
 lin3e720_land.slots 4 49=(25,G,a,b) /\ lin3f01_site.tailData 0 49 (rear49 G a b B) lin3e787_stop.CrossThree 216 428 106 g R /\ c -[tm]->+ dst /\
 lin3f02_child.atChild 1 (lin3e91_chain.Fb1R 1) (lin3e705_end.tailSeed 1+1) (childLead g) (childRuns g R) dst /\
 lin3f79_base.StepOKL (lin3e112_join.scE 1 (lin3e91_chain.Fb1R 1)) obj len e /\ lin3f27_link.frontAt 19 (Pnx (lin3e223_place.upperP 4)) lin3f27_link.FV q e /\ Z.of_nat q=149204%Z /\
 childTape g R=obj (den B 0inf).
Proof.
 intro J. destruct (clock_child B c J) as (G & a & b & g & R & dst & Sl & Run & D & L & Ch).
 destruct (exit4 _ _ _ _ _ _ (lin3e91_chain.Fb1R 1) D L) as (_ & e & o1 & l1 & St1 & Q & Eq).
 pose proof rank49 as W. pose proof exit_size as X. pose proof root_size as Y.
 destruct (root_exact G a b B e (lin3xt6_three.outW kid0 27 106) Sl W Q) as (o2 & l2 & e2 & St2 & F & Dn).
 exists G; exists a; exists b; exists g; exists R; exists dst; exists e2; exists (lin3xt6_three.outW kid0 27 106+2*lin3e223_place.upperP 4+33). do 2 eexists.
 split;[exact Sl|]. split;[exact D|]. split;[exact Run|]. split;[exact Ch|]. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ St1 St2)|]. split;[exact F|].
 split;[revert X Y;generalize (lin3xt6_three.outW kid0 27 106),(lin3e223_place.upperP 4);clear;intros;lia|].
 unfold childTape. rewrite Eq. exact (f_equal o1 Dn).
Qed.
(* from size 149204 over the second row, the single row and the rear to the end size 1022327 *)
Theorem rear_place T w (R:list run) q s N s0 o0 l0 W0 G0 :
 let C:=Pnx T in
 Z.of_nat T=62760%Z -> lin3i13_top.holdAt T w -> Z.of_nat q=149204%Z -> Z.of_nat N=433775%Z ->
 lin3e626_kind.suffix lin3e626_kind.DeathTrain N=den R 0inf ->
 Rep s0 W0 G0 -> lin3f79_base.StepOKL s0 o0 l0 s -> lin3f27_link.frontAt 19 T lin3f27_link.FV q s ->
 exists obj len st r X q' b',StepOKC s0 obj len st /\ obj 0inf=o0 (den (runsZ T w R) 0inf) /\
  lin3f10_guard.rOK r /\ (0<=X)%Z /\ lin3e714_reserve.margin r X KV 0 q' b' st /\
  Z.of_nat q'=1022327%Z /\ (Z.of_nat len<=7*p4 (q'+9))%Z.
Proof.
 intros C ET Hold Q EN Sf Rp0 St0 F.
 assert (EC:C=4*T+8) by reflexivity.
 set (yhi:=q+5+3*T+C+13).
 assert (TG:lin3f31_ten.tenGuard1 19 T w q q yhi lin3f27_link.FV).
 { split;[exact Hold|]. fold C. unfold yhi.
   split;[unfold lin3f10_guard.rOK;lia|]. split;[unfold lin3f10_guard.rOK;lia|].
   split;[lia|]. split;[lia|]. split;[change (0+(T+40)+2<=q+5);lia|].
   split;[apply big_limit;lia|]. split;[apply big_limit;lia|lia]. }
 destruct (lin3f80_f74_low.ten_end 19 T w q q yhi lin3f27_link.FV q s lin3e626_kind.DeathTrain N R s0 o0 l0
   TG (conj (le_n _) (le_n _)) F Sf ltac:(discriminate)
   ltac:(lia) ltac:(fold C;unfold PEof;lia) ltac:(apply big_limit;unfold yhi;lia) St0)
   as (obj & len & st & r & X & k' & h' & q' & b' & Run & E & Rr & Xp & M & Sz & (-> & ->) & Exact & LB).
 exists obj,len,st,r,X. exists q',b'. split;[exact Run|]. split;[exact E|].
 split;[exact Rr|]. split;[exact Xp|]. split;[exact M|].
 specialize (Exact eq_refl). cbn [lin3f80_f74_low.pairGain] in Exact. fold C in Exact.
 split;[clear -ET Q EN EC Exact;lia|].
 specialize (LB W0 G0 Rp0). fold C in LB.
 pose proof (lin3f81_top.p4_mono (q'+7) (q'+9) ltac:(lia)) as M3.
 pose proof (lin3f81_top.p4_mono (PEof C) (q'+9) ltac:(unfold PEof;lia)) as M4.
 clear -LB M3 M4. lia.
Qed.
End J4_e4.
End lin3zl4_leave.

Module lin3zl4_end.
(* The first child step starts at the opening of level 4. *)
(* The second row of level 4: the class of its line and its last prices. *)
Section J4_b4.
Import lin3zl4_child lin3zl4_second lin3zl4_leave lin3zl4_two lin3zl4_clock List Arith NArith ZArith Lia Individual62 ES_v3 ListNotations lin3r_rules
 lin3e52_e2 lin3e20_zone.
Local Open Scope nat_scope.
Lemma plain_second : lin3e725_tag.plainRow (lin3e437_six.secondD 4) (lin3e554_source.initialUpper 4).
Proof. destruct (lin3e596_price.first_band 4 (le_n _)) as (A & B). exact (plain_at 4 (le_n _) A B). Qed.
End J4_b4.
(* Date 48 to the opening of level 5. An even rho leaves a train. *)
Section J4_e5.
Import lin3zl4_child lin3zl4_second lin3zl4_leave lin3zl4_clock List Arith Lia ZArith NArith Individual62 ES_v3 ListNotations lin3r_rules lin3e20_zone
 lin3e514_deficit lin3e437_six lin3e554_source lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
Lemma tape_eq g R : childTape g R=lin3e706_join.incoming 1 (lin3e705_end.tailSeed 1+1) (lin3e108_l1s.trlG 4 g (lin3e706_single.finalPlan 0 216)) (lin3e706_single.rearRuns 0 216 428 106 g R) 0inf.
Proof. reflexivity. Qed.
Definition firstLine k h y := k=KV /\ h=0 /\ y=lin3e53_e3.e3_P.
Definition opening4 := lin3e96_ind.swCfg 0 (lin3e96_ind.SwO (N.to_nat 63084) lin3e52_e2.e2_s lin3e52_e2.e2_n).
Let d := secondD 4. Let r := initialUpper 4. Let T := upstairs 4. Let C := Pnx T.
Theorem level4_crossed res : res<=lin3e53_e3.e3_P-21 ->
 exists dst, opening4 -[tm]->+ dst /\ lin3f85_top.endStateM 1 firstLine res dst.
Proof.
 intro Us.
 destruct join48_4c as (R & v & w & c & Start & J & Sf & Pay & Ex & Ten).
 unfold rear4 in Sf. fold T C in Sf.
 pose proof row4 as ET. fold T in ET. pose proof mid4 as Em.
 pose proof (lin3i13_top.top_pin d r lin3e626_kind.PlainB (N.to_nat 182725) v w (lin3e42_fast.regA_PL 4 2 ltac:(lia)) plain_second
   (width_mass 4 (le_n _)) stable4 Pay Ten Ex prices4) as Contact.
 destruct (clock_tail (runsZ T w R) c J) as (G & a & b & g0 & Rr & dst & e & q & o1 & l1 & Sl & TD & Run & Ch1 & S1 & F & Q & Eq).
 destruct (child_rep _ _ _ _ _ _ Ch1) as (W0 & G0 & Rp).
 destruct (death_size (N.to_nat 182725) C 2 eq_refl ltac:(clear - Em;lia)) as (Kd & Ns). rewrite Kd,Ns in Sf.
 assert (EN:Z.of_nat (N.to_nat 182725+C+2)=433775%Z).
 { assert (EC:C=4*T+8) by reflexivity. clearbody C T. revert Em ET EC. clear. generalize (N.to_nat 182725). intros p A B E. lia. }
 destruct (rear_place T w R q e _ _ o1 l1 _ _ ET (ex_intro _ _ Contact) Q EN Sf Rp S1 F)
   as (o2 & l2 & st & r' & X' & q' & b' & S2 & E2 & R1 & X0 & M & Eq' & Ln).
 rewrite <-E2 in Eq.
 destruct sizes1 as (Q1 & T1 & T2).
 assert (E3:q'=lin3e53_e3.e3_P) by (apply Nat2Z.inj;rewrite Eq';unfold lin3e53_e3.e3_P;rewrite N_nat_Z;reflexivity).
 assert (A:firstLine KV 0 q') by exact (conj eq_refl (conj eq_refl E3)).
 destruct (lin3f85_top.paid_end 1 _ _ _ dst o2 l2 st r' X' KV 0 q' b' res firstLine eq_refl Ch1 S2
   ltac:(rewrite <-tape_eq;exact (eq_sym Eq)) R1 X0 M ltac:(clear - Eq' Q1;lia) ltac:(clear -Eq' E3 Us;lia) Ln A)
   as (c1 & Run1 & End).
 exists c1. exact (conj (progress_trans _ _ _ _ Start (progress_trans _ _ _ _ Run Run1)) End).
Qed.
End J4_e5.
End lin3zl4_end.
