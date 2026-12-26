(* lin3ze2_cellrow (stage lin3ze2; work/lin3ze2/gen_cellrow.py from lin3xz6_cell): THE COLLISION CELL ONE BEFORE ITS LAST DATE (lin3xz6_cell.cell1) READ BY THE CHILD: cell_read from KE / KV head 0, cell_F1 from K1 head 1; exit FV from both.
   The number premise is lin3xz6_cell.apart.   The row (d,r) and the date are arguments; no level, no cap, no test. *)
From L3 Require lin3ze2_child1 lin3ze2_cell lin3xz6_cell lin3f79_base.

From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xz6_num lin3xz6_read lin3xz0_cell lin3xz1_walk lin3xz1_plain lin3xy4_adic lin3xy4_rest lin3xy4_adic lin3xy4_rest lin3xy4_law lin3xy4_walk lin3xx7_law lin3xw8b_num lin3xw8b_read lin3xw8_pick lin3xw4_row lin3xu0_row lin3xu0_state lin3xy0_row lin3xw7_ready lin3xv6_link lin3xv6_kind lin3xw8_fold lin3xw2_fold lin3xv7_num lin3xv7_read lin3f23_bottom lin3ya8_z_xu3_core lin3xu3_core lin3b1_jump lin3e105_skel lin3e35_hcr lin3e42_fast lin3e722_place lin3e271_full lin3e772_index lin3e775_seed lin3e775_walk lin3e666_tail lin3e674_clock lin3e305_room lin3i12_fee lin3e83_law lin3e35_kap lin3e39_inst lin3e38_lvl lin3ex5_tie lin3xx0_root lin3e775_law lin3xx7_strip lin3xu0_walk lin3ya8_z_xu0_walk lin3xd7_spent lin3e111_marg lin3e554_source lin3e653_start lin3e671_law lin3v13_scan lin3xs6_z_v13_scan.
From L3 Require lin3e20_zone lin3e573_order lin3e716_iter lin3e725_tag lin3e766_roll lin3f27_link lin3h97_row lin3i42_link.
From L3 Require lin3xy4_cell lin3xy4_adic lin3xy4_rest lin3xy4_law lin3xy4_walk lin3xx7_law lin3xw8b_num lin3xw8b_read lin3xw8_pick lin3xw4_row lin3xu0_row lin3xu0_state lin3xy0_row lin3xw7_ready lin3xv6_link lin3xv6_kind lin3xw8_fold lin3xw2_fold lin3xv7_num lin3xv7_read lin3f23_bottom lin3ya8_z_xu3_core lin3xu3_core lin3b1_jump lin3e105_skel lin3e35_hcr lin3e42_fast lin3e722_place lin3e271_full lin3e772_index lin3e775_seed lin3e775_walk lin3e666_tail lin3e674_clock lin3e305_room lin3i12_fee lin3e83_law lin3e35_kap lin3e39_inst lin3e38_lvl lin3ex5_tie lin3xx0_root lin3e775_law lin3xx7_strip lin3xu0_walk lin3ya8_z_xu0_walk lin3xd7_spent lin3e111_marg lin3e554_source lin3e653_start lin3e671_law lin3v13_scan lin3xs6_z_v13_scan.
From L3 Require lin3e20_zone lin3e573_order lin3e716_iter lin3e725_tag lin3e766_roll lin3f27_link lin3h97_row lin3i42_link.
From L3 Require lin3e331_unit.
From L3 Require lin3h24_two lin3e111_int lin3e767_fund lin3e768_prior lin3w01_ties lin3exi_bottom lin3e40_w4 lin3e38_sz lin3e9_unit lin3xv4_visit lin3xv4_read lin3ya8_z_xv4_read lin3ya8_z_xt2_read lin3xt2_even lin3e695_drop lin3e570_row lin3e729_caller lin3e722_price lin3e565_seed lin3e565_tail lin3e766_growth lin3e663_drift lin3e664_head lin3e675_zero lin3e716_rear lin3e108_end lin3xe5_cut lin3x11_guard lin3h78_wide lin3w11_rows lin3w12_rowg lin3f56_lean lin3i49_form lin3i41_prices lin3e735_fee lin3f27_link.
From L3 Require lin3xx7_strip lin3xx7_read lin3xd0_row lin3xt9_core lin3e664_solid lin3e544_head lin3e530_ledger lin3e566_stream lin3xw4_link lin3xw4_visit lin3xw4_num lin3xw4_read lin3xw4_res lin3xu2_core lin3xu2_row lin3xu2_seed lin3ya8_z_xu3_core lin3xu3_back lin3e288_reserve lin3exk_root lin3xu3_num lin3e776_enough lin3e42_fast lin3e39_sz lin3h101_row lin3e724_tok lin3e722_gap lin3e768_prior lin3e767_fund lin3e570_slots lin3e566_core lin3e669_align lin3e525_tick lin3e594_prefix lin3e774_residue lin3e772_index lin3e271_full lin3e9_unit lin3e39_inst.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e714_train lin3xs6_z_e714_train lin3e717_paid lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e594_prefix lin3e716_iter lin3e725_tag lin3e727_six lin3xs6_z_e727_six lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3h97_scan lin3h97_link lin3xs6_z_h97_link lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3xs6_z_i03_scan lin3i44_tape lin3xs6_z_i44_tape.
From L3 Require Import lin3v11_tie lin3xs6_z_v11_tie lin3v11_tierows lin3xs6_z_v11_tierows lin3v13_link lin3xs6_z_v13_link lin3x92_scan lin3xs6_z_x92_scan.
From L3 Require lin3e331_unit.
From L3 Require lin3h24_two lin3e111_int lin3e767_fund lin3e768_prior lin3w01_ties lin3exi_bottom lin3e40_w4 lin3e38_sz lin3e9_unit lin3xv4_visit lin3xv4_read lin3ya8_z_xv4_read lin3ya8_z_xt2_read lin3xt2_even lin3e695_drop lin3e570_row lin3e729_caller lin3e722_price lin3e565_seed lin3e565_tail lin3e766_growth lin3e663_drift lin3e664_head lin3e675_zero lin3e716_rear lin3e108_end lin3xe5_cut lin3x11_guard lin3h78_wide lin3w11_rows lin3w12_rowg lin3f56_lean lin3i49_form lin3i41_prices lin3e735_fee lin3f27_link.
From L3 Require lin3xx7_strip lin3xx7_read lin3xd0_row lin3xt9_core lin3e664_solid lin3e544_head lin3e530_ledger lin3e566_stream lin3xw4_link lin3xw4_visit lin3xw4_num lin3xw4_read lin3xw4_res lin3xu2_core lin3xu2_row lin3xu2_seed lin3ya8_z_xu3_core lin3xu3_back lin3e288_reserve lin3exk_root lin3xu3_num lin3e776_enough lin3e42_fast lin3e39_sz lin3h101_row lin3e724_tok lin3e722_gap lin3e768_prior lin3e767_fund lin3e570_slots lin3e566_core lin3e669_align lin3e525_tick lin3e594_prefix lin3e774_residue lin3e772_index lin3e271_full lin3e9_unit lin3e39_inst.
From L3 Require Import lin3ya8_z_xv4_link.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Transparent rearAfter savedCount.
Local Open Scope nat_scope.
Local Notation AP := lin3e9_unit.AP.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Section Row.
Variables (d:ldat) (r:Z) (u i:nat).
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r u).
Local Notation X := (4^Z.of_nat (dP d))%Z.
Local Notation t := (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)).
Local Notation b := (lin3e570_row.rowPrice d r (S t)).
Local Notation c := (lin3e570_row.rowPrice d r (S (S t))).
Hypothesis H : lin3xz6_cell.cell1 d r u i.
Let RA : lin3e42_fast.RegA P := proj1 H.
Let Pl : lin3e725_tag.plainRow d r := proj1 (proj2 H).
Hypothesis Lo : (3999*X<150*(12*Z.of_nat P+16+4*y))%Z.
Hypothesis Hi : (15*(12*Z.of_nat P+16+4*y)<=472*X)%Z.
Hypothesis Apart : lin3xz6_cell.apart d r u.
Local Notation g1 := (lin3xy4_rest.restForm P y b c).
Local Notation fee := (lin3e271_full.train_cost P b c).
Local Notation slot := (lin3xw4_visit.deepSlot (fun P0=>lin3xu2_row.cascadeBack P0 0) d y (lin3e729_caller.returnFields d r u)).
Theorem cell_read mg : rOK mg -> rOK (mg+1) -> lin3ze2_child1.zeroL P mg lin3f27_link.FV slot.
Proof.
 intros R0 R1. intros q s Q1 Q2 Fr. unfold lin3ze2_child1.reach.
  destruct (lin3xz6_cell.slot_cell d r u i H (lin3xz6_cell.phase_c d r u i H)) as (js & gf & F & _ & Pb & Rb). unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F.
 pose proof (lin3xz6_cell.rest_at d r u i H Lo Hi) as ((v & Ec) & Eg & Pos). pose proof (lin3xz6_cell.u_far d r u i H) as U.  pose proof (proj1 (proj1 RA)) as Big. pose proof (proj1 (proj2 Pl)) as D4.
 pose proof (lin3xz6_cell.low_slot d r u i H) as Sl. pose proof (lin3xz6_cell.row_mod d r u i H) as X3.
 pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ld & (On & _) & H2 & J1 & J2 & W) & _).
 pose proof (lin3xx7_read.low_facts P (dh d) 0 y (proj1 RA) (proj1 (proj2 RA)) D4 X3 H2 J1 J2 W (lin3xz6_cell.Y0 d r u i H) Ld Sl On) as Fa. rewrite Ec in Fa. destruct Fa as (_ & _ & _ & All & Tk & T0 & _).
 cbn [List.app List.map] in All. inversion_clear All as [|? ? Hm _].
 assert (Gg:Z.to_N g1=Z.to_N (Z.of_N fee-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P y))) by (rewrite Eg;reflexivity).
 destruct (lin3xz6_cell.cell_pick d r u i H Lo Hi Apart) as [Rm|(w & Wh & CB & Eb)].
 - rewrite Gg in Rm.
   destruct (lin3xw8b_read.read_drop7 0 mg P (Z.to_N (v-2)) nil (2*P+2) _ _ 1 q s (Nat.le_0_l _) ltac:(lia) R0 R1 ltac:(constructor;[exact Hm|constructor]) Tk T0 eq_refl ltac:(cbn [length];lia) Rm Q1 Q2 Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
   pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm. assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
   destruct (lin3ya8_z_xu3_core.lone_word (mg+1) P 1 (q+2*P+6+0) e1 gf ltac:(lia) R ltac:(lia) D4 (proj1 (proj2 RA)) ltac:(lia) ltac:(lia) Pb Rb M1) as (e & It & End).
   do 2 eexists. exists e,(q+4*P+13). split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ S1 (lin3xu3_core.itemX 0 _ _ _ It))|]. split.
   + replace (q+4*P+13) with (q+2*P+6+0+1+(2*P+3)+3) by lia. exact End.
   + split;[lia|]. split;[lia|].
     intro T. unfold lin3xu2_row.cascadeBack. rewrite Ec. unfold lin3xu2_row.dropped,lin3xu2_row.shortTape. cbn [List.app List.map]. replace (P+P+3) with (S (2*P+2)) by lia.
     cbn [List.app] in D1. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
 - rewrite Gg in CB,Eb. rewrite <-(N2Z.inj_mul 6) in Wh.
   destruct (lin3xw8b_read.read_coll7 0 mg P (Z.to_N (v-2)) (Z.to_N (lin3e775_walk.shortToken P P (lin3e775_seed.lowStart P y)-2)) _ gf w q s (Nat.le_0_l _) ltac:(lia) D4 (proj1 (proj2 RA)) R0 R1 Hm Tk T0 Wh CB Eb Pb Rb Q1 Q2 Fr) as (o & l & e & S1 & Me & D1).
   exists o,l,e,(q+4*P+13). split;[exact S1|]. split.
   + exact Me.
   + split;[lia|]. split;[lia|].
     intro T. unfold lin3xu2_row.cascadeBack. rewrite Ec. unfold lin3xu2_row.dropped,lin3xu2_row.shortTape. cbn [List.app List.map]. replace (P+P+3) with (2*P+3) by lia. exact (D1 T).
Qed.
Theorem cell_F1 mg : rOK mg -> rOK (mg+1) -> lin3ze2_child1.oneL P mg lin3f27_link.FV slot.
Proof.
 intros R0 R1 q s Q1 Q2 Fr. unfold lin3ze2_child1.reach.
  destruct (lin3xz6_cell.slot_cell d r u i H (lin3xz6_cell.phase_c d r u i H)) as (js & gf & F & _ & Pb & Rb). unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F.
 pose proof (lin3xz6_cell.rest_at d r u i H Lo Hi) as ((v & Ec) & Eg & Pos). pose proof (lin3xz6_cell.u_far d r u i H) as U.  pose proof (proj1 (proj1 RA)) as Big. pose proof (proj1 (proj2 Pl)) as D4.
 pose proof (lin3xz6_cell.low_slot d r u i H) as Sl. pose proof (lin3xz6_cell.row_mod d r u i H) as X3.
 pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ld & (On & _) & H2 & J1 & J2 & W) & _).
 pose proof (lin3xx7_read.low_facts P (dh d) 0 y (proj1 RA) (proj1 (proj2 RA)) D4 X3 H2 J1 J2 W (lin3xz6_cell.Y0 d r u i H) Ld Sl On) as Fa. rewrite Ec in Fa. destruct Fa as (_ & _ & _ & All & Tk & T0 & _).
 cbn [List.app List.map] in All. inversion_clear All as [|? ? Hm _].
 assert (Gg:Z.to_N g1=Z.to_N (Z.of_N fee-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P y))) by (rewrite Eg;reflexivity).
 destruct (lin3xz6_cell.cell_pick1 d r u i H Lo Hi Apart) as [Rm|(w & Wh & CB & Eb)].
 - rewrite Gg in Rm.
   destruct (lin3ze2_cell.read_dropG mg P (Z.to_N (v-2)) _ _ 1 q s ltac:(lia) R0 R1 Hm Tk T0 Rm Q1 Q2 Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
   pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm. assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
   destruct (lin3ya8_z_xu3_core.lone_word (mg+1) P 1 (q+2*P+6) e1 gf ltac:(lia) R ltac:(lia) D4 (proj1 (proj2 RA)) ltac:(lia) ltac:(lia) Pb Rb M1) as (e & It & End).
   do 2 eexists. exists e,(q+4*P+13). split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ S1 (lin3xu3_core.itemX 0 _ _ _ It))|]. split;[|split;[lia|split;[lia|]]].
   + replace (q+4*P+13) with (q+2*P+6+1+(2*P+3)+3) by lia. exact End.
   + intro T. unfold lin3xu2_row.cascadeBack. rewrite Ec. unfold lin3xu2_row.dropped,lin3xu2_row.shortTape. cbn [List.app List.map]. replace (P+P+3) with (2*P+3) by lia.
     rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
 - rewrite Gg in CB,Eb. rewrite <-(N2Z.inj_mul 6) in Wh.
   destruct (lin3ze2_cell.read_collG mg P (Z.to_N (v-2)) (Z.to_N (lin3e775_walk.shortToken P P (lin3e775_seed.lowStart P y)-2)) _ gf w q s ltac:(lia) D4 (proj1 (proj2 RA)) R0 R1 Hm Tk T0 Wh CB Eb Pb Rb Q1 Q2 Fr) as (o & l & e & S1 & Me & D1).
   exists o,l,e,(q+4*P+13). split;[exact S1|]. split;[exact Me|]. split;[lia|]. split;[lia|].
   intro T. unfold lin3xu2_row.cascadeBack. rewrite Ec. unfold lin3xu2_row.dropped,lin3xu2_row.shortTape. cbn [List.app List.map]. replace (P+P+3) with (2*P+3) by lia. exact (D1 T).
Qed.
End Row.
