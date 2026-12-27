From L3 Require Import b2_to_e25_far2 d0_to_e12_ret e110_to_h08_path e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie e229_to_e302_slope
 e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_i25_sizes e259_to_i38_budget e26_to_e485_digits e27_to_e38_up e27_to_xv8_fall
 e30_to_e40_chk e313_to_e593_input e318_to_e675_turn e343_to_e695_law e38_to_e772_index e39_to_w08_pow e445_to_i49_final e448_to_f23_slots
 e491_to_e706_join e499_to_e512_hit e547_to_h17_limit e650_to_xv4_visit e678_to_e716_rear e732_to_v12_mid e736_to_x05_slot e74_to_e196_spill
 e775_law_to_law e775_to_xu2_fall exi_to_exk_root exk_to_xt9_core i24_to_x05_three r13_to_r13_tlaw w22_to_xh1_guard xd0_to_zg_restnum.
(* The cascade at the root, off the line: the contact is past the last landing of size P. Any level n (pinch, fold and child: the root is the same frame
   lowD k 3), any odd root date. *)
From L3 Require lin3e93_sweep lin3e0_fastphi lin3e777_child.
From Coq Require Import List Arith Lia ZArith NArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3e9_unit lin3e8_arith lin3e9_inv lin3e221_loop lin3e41_tow lin3e15_ucls lin3b1_jump lin3e35_kap lin3e15_cross.
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e8_arith lin3e9_inv lin3e11_inv lin3e34_tr lin3e221_loop lin3e223_place lin3e20_zone lin3e41_tow
 lin3e525_tick lin3e227_upper lin3e15_ucls lin3e570_row lin3e774_residue lin3e38_sz lin3e38_lvl lin3e573_order lin3e594_prefix lin3e668_law
 lin3e671_law lin3e259_index lin3e257_measured lin3e669_origin lin3e669_align lin3e669_entry lin3e672_lean lin3e673_free lin3e716_rear lin3e716_fields
 lin3e720_land lin3e786_switch lin3e786_fields lin3v09_root lin3e323_land lin3e664_solid lin3e544_head lin3e530_ledger lin3b1_jump lin3e35_hcr
 lin3e35_kap lin3e15_cross lin3r13_tlaw lin3xu2_core lin3xu2_row.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR AP lin3h15_e504_hist.due.
Local Notation contact := lin3x05_guard.contact.
(* the scan of a root whose contact is past the last landing of size P: every earlier contact is paid *)
Lemma high_scan k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let m:=markerAt 2 C in
 let P:=dP d in let a:=rowIn d r C in let rs:=saved d r C m in let x:=valueAt d r C m in
 6<=k -> lin3e548_cut.firstOver k C -> C mod 2=1 -> (AP P<x<tollL P)%Z -> (9*Z.of_nat P+102<=x-tollL P+tollL (P-1))%Z -> (x-tollL P+tollL (P-1)<=AP (P-1))%Z ->
 highScan d a rs /\ lastPaid P a rs=x /\ removelast (newL P a rs)=saved d r (S C) m /\ intact d r (S C) m.
Proof.
 intros d r m P a rs x K F Odd Pr Lo Hi.
 destruct (bottom_ready k K) as [V Rap]. fold d r in V. pose proof V as (D & Reg & Cap & Low).
 destruct (bottom_ledger k 3 ltac:(lia)) as (_ & _ & _ & _ & Gap). fold d P in Gap.
 destruct (lin3xe3_root.half_facts k C K Odd) as (E1 & E2 & E3 & E4 & MC & _). fold m in E1,MC.
 pose proof (lin3xe3_root.early_bounds k C K Odd Pr) as Now. fold d r m P in Now.
 destruct (lin3xe3_root.early_paid k C K F Odd Pr) as [Pay New]. fold d r m in Pay,New.
 assert (B:Forall (fun v=>(dlo d<=v<=AP P)%Z) rs).
 { unfold rs,saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. rewrite Forall_map,Forall_forall.
   intros i I. apply in_seq in I. split;[exact (floor_value d r (C-1) i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r (C-1) i C i D Cap ltac:(lia) ltac:(lia) ltac:(lia) (le_n _)) (proj2 (Now i ltac:(lia)))). }
 assert (Sol:intact d r C m) by (unfold intact,solid;eapply Forall_impl;[|exact B];intros v Hv;exact (Gap v Hv)).
 destruct (solid_record d r C m D Sol MC) as [Last Rest]. fold P a in Last,Rest.
 assert (E:List.map gz (passGaps d r C m)=List.map (gOut (KR P)) rs).
 { unfold passGaps,gapsOf. fold P rs. rewrite List.map_map. apply List.map_ext_in. intros v Hv.
   rewrite Forall_forall in B. specialize (Gap v (B v Hv)). unfold gz,gOut. rewrite Z2N.id by lia. lia. }
 assert (NL:newL P a rs=trR (KR P) a (List.map gz (passGaps d r C m))) by (rewrite E;reflexivity).
 assert (LP:lastPaid P a rs=x) by (unfold lastPaid;rewrite NL,trR_last;exact Last).
 assert (RL:removelast (newL P a rs)=saved d r (S C) m).
 { rewrite NL,Rest. unfold saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by lia. reflexivity. }
 split;[|exact (conj LP (conj RL New))].
 pose proof (proj1 Reg) as Big. pose proof (proj1 Pr) as X0.
 assert (AP0:(0<=AP P)%Z) by (pose proof (proj1 (lin3e672_budget.two_landings P Reg));(clear - H P;lia)).
 assert (Land:(0<=lin3e108_end.UKg (P-1)-lin3e108_end.UKg P+x)%Z /\ LandG (dcl d) (P-1) (Z.to_N (lin3e108_end.UKg (P-1)-lin3e108_end.UKg P+x))).
 { assert (HP:P=PL k 1) by reflexivity. pose proof (lin3e38_win.P2_ka k ltac:(lia)) as Size. change (Pnx (PK k)) with (PL k 1) in Size.
   apply (lin3xu2_inst.high_land d x (lin3e679_cfz.bottom_wide k K));[lia|change (dh d) with (k+5);lia|exact (lin3xe3_root.root_residue k C K F Odd)|].
   split.
   - change (Z.of_N (9*N.of_nat (P-1)+108+3)<=x-tollL P+tollL (P-1))%Z. clear - Big Lo P d x;lia.
   - change (ub (dcl d)) with 3%N. change (uD (dcl d)) with 4%Z.
     pose proof (lin3e38_sz.AP_R P Reg) as A0. pose proof (lin3e9_inv.AP_closed (P-1) ltac:(lia)) as A1.
     pose proof (LpN_Z (P-1)) as L1. fold P in Big |- *. clear - A1 Big Hi L1 Lo P x;lia. }
 unfold highScan. fold P. rewrite LP. split;[exact D|]. split;[exact Reg|]. split;[exact Gap|]. split;[exact B|]. split;[|split;[lia|exact Land]].
 rewrite RL. unfold saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by lia.
 rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I. split;[exact (Now i ltac:(lia))|exact (proj2 (Pay i ltac:(lia)))].
Qed.

Local Opaque lin3xd0_row.shortScan highScan.
Local Open Scope Z_scope.
(* the contact is past AP and its landing at size P - 1 is in range (from 480 X + 60 (9P + 102) on, 15A) *)
Definition pastSlot k := let P:=upperP k in let x:=contact k in
 AP P<x<tollL P /\ 9*Z.of_nat P+102<=x-tollL P+tollL (P-1) /\ x-tollL P+tollL (P-1)<=AP (P-1).
