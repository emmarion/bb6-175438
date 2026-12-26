(* lin3xg3_fall (written by work/lin3xg3/gen_lean.py): lin3x29_guard.lean_fall / lean_debris with the contact up to 9.9*4^P *)
From L3 Require lin3x29_guard lin3b1_jump lin3d25_window lin3e105_skel lin3e108_end lin3e108_l1 lin3e15_cross lin3e15_ucls lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e24_law lin3e257_gate lin3e257_measured lin3e259_index lin3e305_room lin3e35_hcr lin3e35_kap lin3e38_lvk lin3e38_lvl lin3e38_sz lin3e41_tow lin3e525_tick lin3e573_order lin3e57_fun lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_head lin3e675_zero lin3e678_range lin3e678_scale lin3e695_base lin3e707_token lin3e714_train lin3e716_iter lin3e716_rear lin3e717_paid lin3e722_price lin3e725_tag lin3e735_plain lin3e766_lean lin3e93_sweep lin3e9_unit lin3f10_guard lin3f27_fold lin3f27_link lin3h15_e504_hist lin3h17_e512_turn lin3h70_root lin3h78_wide lin3h92_meter lin3h95_root lin3h95_scale lin3h97_row lin3h98_mass lin3h99_price lin3i42_link lin3i43_root lin3i43_rslot lin3k_phi lin3s6_kd lin3s7_blk lin3v13_scan lin3x10_leanroot lin3x10_mergeroot lin3x11_debok lin3x11_guard lin3x11_rowm lin3x29_debris.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3d25_window lin3e57_fun lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e35_hcr lin3e15_cross lin3e9_unit lin3b1_jump lin3s7_blk lin3f10_guard lin3e221_loop lin3e93_sweep lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e525_tick lin3h17_e512_turn.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation APz := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation FV := lin3f27_link.FV.
Local Notation markerAt := lin3e259_index.markerAt.
Section Lean.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation QL := (lastTurnL ka).
Local Notation C := (4*m+12).
Local Notation P0 := (upperP ka).
Local Notation x0 := (valueAt d0 r0 C (markerAt 2 C)).
Local Notation H0 := (@lin3h17_e512_turn.refund true ka (2*m+4)).
Hypothesis K : 7<=ka.
Hypothesis LR : lin3x10_leanroot.leanRootAt n m.
Hypothesis Band : (8*4^Z.of_nat P0<x0 /\ 10*x0<=99*4^Z.of_nat P0)%Z.
Lemma big_p : 976<=P0.
Proof. exact (proj1 (lin3e38_lvl.regPL ka 1 ltac:(clear - K;lia))). Qed.
Theorem lean_fall : lin3e716_rear.fall d0 x0=P0-1.
Proof.
 unfold lin3e716_rear.fall. change (dP d0) with P0. rewrite lin3e108_end.UKg_C.
 pose proof (lin3x29_guard.class_x n m LR) as (X1 & X2).
 pose proof (lin3e38_lvl.regPL ka 1 ltac:(clear - K;lia)) as Rg. change (lin3e38_sz.RegSz P0) in Rg.
 pose proof (lin3h78_wide.ap_form _ Rg) as Af. pose proof (lin3h78_wide.toll_form _ Rg) as Tf.
 change (lin3d25_window.UoN P0+lin3s6_kd.KdC P0)%Z with (tollL P0).
 pose proof big_p as B.
 assert (Hu:(0<=Z.of_N (lin3e15_ucls.ub (dcl d0))<=3 /\ 0<=lin3e15_cross.uD (dcl d0)<=1000)%Z) by (vm_compute;repeat split;discriminate).
 apply lin3e678_scale.scale_at. unfold lin3e678_range.startBand. rewrite lin3s7_blk.LpN_S.
 pose proof (pow4_L (P0-1)) as G. replace (S (P0-1)) with P0 in G by (clear - B;lia).
 pose proof (lin3e38_lvk.p4_lin P0 ltac:(clear - B;lia)) as Pl.
 pose proof Band as Bd.
 revert X1 X2 Af Tf Hu G Pl B Bd. generalize x0 (tollL P0) (APz P0) (4^Z.of_nat P0)%Z (LpN (P0-1)) (lin3e15_ucls.ub (dcl d0)) (lin3e15_cross.uD (dcl d0)) P0.
 clear. intros. lia.
Qed.
Local Notation A0 := (lin3x11_debok.gapA P0 x0).
Local Notation Y0 := (Z.to_N (Z.of_N H0-4*(tollL P0-x0)-12)).
Theorem lean_debris : lin3x29_debris.leanOK P0 A0 Y0 /\ lin3e105_skel.rN Y0=3 /\
 forall ws X,lin3x10_leanroot.leanB n m ws X=lin3x29_debris.leanRear P0 A0 Y0 (lin3f27_fold.rowsRuns ws X).
Proof.
 pose proof (lin3x29_guard.class_x n m LR) as (X1 & X2). pose proof (lin3x29_guard.refund_three n m K LR) as (Hb & Hm). pose proof big_p as B.
 pose proof (lin3e717_paid.toll_digit ka K) as T4.
 assert (X4:(x0 mod 4=3)%Z) by (apply lin3e725_tag.plain_digit;[exact (lin3x29_guard.pl0 n K)|rewrite (lin3x29_guard.mark_c m);clear;lia]).
 pose proof (lin3e38_lvl.regPL ka 1 ltac:(clear - K;lia)) as Rg. change (lin3e38_sz.RegSz P0) in Rg.
 pose proof (lin3h78_wide.ap_form _ Rg) as Af. pose proof (lin3h78_wide.toll_form _ Rg) as Tf.
 pose proof (lin3e38_lvk.p4_lin P0 ltac:(clear - B;lia)) as Pl.
 assert (E4:p4 P0=(4^Z.of_nat P0)%Z) by apply p4_eq.
 assert (Mo:(256*p4 P0<=p4 (Pnx P0))%Z).
 { rewrite !p4_eq. change 256%Z with (4^4)%Z. rewrite <-Z.pow_add_r by (clear;lia). apply Z.pow_le_mono_r;[clear;lia|unfold Pnx;clear;lia]. }
 assert (Yv:Z.of_N Y0=(Z.of_N H0-4*(tollL P0-x0)-12)%Z).
 { apply Z2N.id. revert X1 X2 Hb Af Tf Pl E4 Mo B. generalize x0 (tollL P0) (APz P0) (Z.of_N H0) (p4 (Pnx P0)) (p4 P0) (4^Z.of_nat P0)%Z P0. clear. intros. lia. }
 assert (Av:Z.of_N A0=(3*(tollL P0-x0)+12)%Z).
 { unfold lin3x11_debok.gapA. apply Z2N.id. clear - X2. lia. }
 split;[|split].
 - unfold lin3x29_debris.leanOK. split;[|rewrite Yv,Av;split].
   + apply (proj2 (lin3x11_debok.rN3 _)). rewrite Av. clear - T4 X4. revert T4 X4. generalize (tollL P0) x0. intros. lia.
   + revert X1 X2 Af Tf Pl E4 Mo B. generalize x0 (tollL P0) (APz P0) (p4 (Pnx P0)) (p4 P0) (4^Z.of_nat P0)%Z P0. clear. intros. lia.
   + revert X1 X2 Hb Af Tf Pl E4 Mo B. generalize x0 (tollL P0) (APz P0) (Z.of_N H0) (p4 (Pnx P0)) (p4 P0) (4^Z.of_nat P0)%Z P0. clear. intros. lia.
 - apply (proj2 (lin3x11_debok.rN3 _)). rewrite Yv. clear - T4 X4 Hm. revert T4 X4 Hm. generalize (tollL P0) x0 (Z.of_N H0). intros. lia.
 - intros ws X. pose proof (lin3x10_leanroot.lean_shape n m ws X (proj1 (proj2 (proj2 LR)))) as E. cbv zeta in E. rewrite E,lean_fall. clear E.
   change (dP d0) with P0. unfold lin3e766_lean.slotChild,lin3e108_l1.leanRuns,lin3e108_l1.leanGs.
   replace (P0-(P0-1)-1) with 0 by (clear - B;lia). unfold lin3x29_debris.leanRear,lin3x11_debok.gapA.
   change (map (fun b=>(b-2)%N) (rev (lin3e24_law.frB (P0-1) 0))) with (@nil N). cbn [List.app trailRuns runsA].
   replace (Z.to_N (3*(tollL P0-x0)+14)-2)%N with (Z.to_N (3*(tollL P0-x0)+12)) by (clear - X2;lia).
   replace (N.of_nat (6*lin3k_phi.Lp (P0-1))) with (lin3e525_tick.sixGap (P0-1)) by (unfold lin3e525_tick.sixGap;pose proof (lin3e57_fun.LpF_nat (P0-1));lia).
   reflexivity.
Qed.
End Lean.
