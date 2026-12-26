From L3 Require lin3b1_jump lin3d25_window lin3e105_skel lin3e108_end lin3e108_l1 lin3e15_cross lin3e15_ucls lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e24_law lin3e257_gate lin3e257_measured lin3e259_index lin3e305_room lin3e35_hcr lin3e35_kap lin3e38_lvk lin3e38_lvl lin3e38_sz lin3e41_tow lin3e525_tick lin3e573_order lin3e57_fun lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_head lin3e675_zero lin3e678_range lin3e678_scale lin3e695_base lin3e707_token lin3e714_train lin3e716_iter lin3e716_rear lin3e717_paid lin3e722_price lin3e725_tag lin3e735_plain lin3e766_lean lin3e93_sweep lin3e9_unit lin3f10_guard lin3f27_fold lin3f27_link lin3h15_e504_hist lin3h17_e512_turn lin3h70_root lin3h78_wide lin3h92_meter lin3h95_root lin3h95_scale lin3h97_row lin3h98_mass lin3h99_price lin3i42_link lin3i43_root lin3i43_rslot lin3k_phi lin3s6_kd lin3s7_blk lin3v13_scan lin3x10_leanroot lin3x10_mergeroot lin3x11_debok lin3x11_guard lin3x11_rowm lin3x29_debris.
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
Lemma pl0 : lin3e725_tag.plainRow d0 r0.
Proof.
 split;[exact (proj1 (lin3h70_root.bottom_readyL true ka K))|]. split.
 - rewrite (lin3h95_root.root_size ka 3). apply Nat.mod_divide;[clear;lia|]. exists (PK ka+2). unfold Pnx. clear. lia.
 - intro x. rewrite (lin3h95_root.root_lam ka 3),(lin3h95_root.root_kap ka 3). exact (lin3e735_plain.tier_residue ka 0 K x).
Qed.
Lemma class_x : (APz P0<x0<tollL P0)%Z.
Proof. exact (proj1 (proj2 (proj2 LR))). Qed.
Lemma mark_c : markerAt 2 C=2*m+6.
Proof. unfold lin3e259_index.markerAt. rewrite <-(Nat.div_unique (C+1) 2 (2*m+6) 1) by (clear;lia). reflexivity. Qed.
Lemma half_s : S C/2=2*m+6.
Proof. symmetry. apply (Nat.div_unique (S C) 2 (2*m+6) 1);clear;lia. Qed.
Lemma lean_prices : forall j,j<2*m+6 -> (valueAt d0 r0 C j<=APz (dP d0))%Z.
Proof.
 intros j Hj. pose proof (proj1 pl0) as V. pose proof V as (D & _ & Cap & _).
 pose proof class_x as (X1 & X2). rewrite mark_c in X1,X2.
 pose proof (lin3x10_mergeroot.toll_three P0 (lin3e38_lvl.regPL ka 1 ltac:(clear - K;lia))) as T3.
 pose proof (lin3h98_mass.ap_low P0 (lin3e38_lvl.regPL ka 1 ltac:(clear - K;lia))) as Al.
 assert (A0:(0<=APz P0)%Z).
 { pose proof (Z.pow_le_mono_r 4 2 (Z.of_nat P0) ltac:(clear;lia)) as W. change (4^2)%Z with 16%Z in W.
   specialize (W ltac:(unfold upperP,Pnx;clear;lia)). clear - W Al. lia. }
 assert (T:(3*valueAt d0 r0 C (2*m+5)<=valueAt d0 r0 C (S (2*m+5)))%Z).
 { apply lin3x11_guard.third_marker;[exact D|rewrite (lin3h95_root.root_kap ka 3);exact (lin3e305_room.kap_all ka 0 ltac:(clear - K;lia))|rewrite (lin3h95_root.root_lam ka 3);vm_compute;discriminate|clear;lia|].
   replace (S (2*m+5)) with (2*m+6) by (clear;lia). clear - X1 A0. lia. }
 replace (S (2*m+5)) with (2*m+6) in T by (clear;lia).
 pose proof (lin3e573_order.mark_order d0 r0 C j C (2*m+5) D Cap ltac:(clear - Hj;lia) ltac:(clear;lia) (le_n _) ltac:(clear - Hj;lia)) as O.
 change (dP d0) with P0. clear - O T X2 T3. lia.
Qed.
Section Guard.
Hypothesis Zero : (valueAt d0 r0 QL 0<=APz (dP d0))%Z.
Hypothesis Big : 2*(8*ka+64)<=C.
Theorem lean_layers : S C<QL /\ lin3v13_scan.guardsV d0 r0 (S C) (S C/2) (S (QL-S C)).
Proof.
 destruct (lin3x10_leanroot.lean_ready n m K LR) as (_ & Keep & Late). split;[exact Late|].
 destruct (lin3h70_root.bottom_readyL true ka K) as [V A].
 assert (Pq:0<wideMarker d0 r0 QL) by (apply lin3i43_root.pos_wide;[clear - Late;lia|exact Zero]).
 assert (Pos:forall a,a<=QL-S C -> 0<wideMarker d0 r0 (S C+a)).
 { intros a Le. destruct (Keep a) as (_ & _ & Fo & _).
   pose proof (proj2 (lin3e663_drift.drift d0 r0 (S C+a) 0 (QL-(S C+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I0.
   replace (S C+a+(QL-(S C+a))) with QL in I0 by (clear - Le Late;lia). clear - I0 Pq. lia. }
 intros a J. cbv zeta.
 split;[exact (Pos a ltac:(clear - J;lia))|]. split;[exact (Keep a)|]. split.
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + rewrite Nat.add_0_r,half_s. apply lin3e725_tag.tags_before;[exact pl0|clear;lia|].
     exact lean_prices.
   + rewrite Nat.add_succ_r. exact (lin3e725_tag.emitted_tags d0 r0 (S C+a) pl0).
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + right. split;[reflexivity|]. rewrite Nat.add_0_r.
     destruct (Keep 0) as (_ & Fit & _). cbn [lin3e716_iter.savedCount] in Fit. rewrite Nat.add_0_r in Fit.
     unfold lin3e675_zero.fitsRow,lin3e664_head.pays in Fit. cbv zeta in Fit.
     destruct Fit as [X|[X Y]];[left;exact X|].
     destruct (Nat.lt_ge_cases (wideMarker d0 r0 (S C)) (S C/2)) as [Lt|Ge];[left;exact Lt|right].
     split;[apply Nat.le_antisymm;assumption|exact Y].
   + left. left. destruct (Keep a) as (_ & _ & Fo & _).
     pose proof (proj2 (lin3e663_drift.next_bar d0 r0 (S C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
     change (lin3e663_rate.retreat 0) with 17 in Dn. pose proof (Pos (S a) ltac:(clear - J;lia)) as Z.
     rewrite (Nat.add_succ_r (S C) a) in Z |- *. clear - Dn Z. lia.
Qed.
Theorem lean_guard (fr:lin3f27_link.front) lo hi : fr<>FV ->
 Pnx (dP d0)+39<=lo -> hi+lin3f27_link.rowGrow d0 r0 (S C) (S QL)+3<=lin3e714_train.limit (dP d0) ->
 lin3x11_rowm.rowGuardM 9 d0 r0 (S C) (S C/2) (S QL) (fr,3) lo hi /\
 0<savedCount d0 r0 (S C) (S C/2) (S QL-S C).
Proof.
 intros Nf Lo Hi. destruct lean_layers as (Cq & Sw).
 assert (Et:S QL-S C=S (QL-S C)) by (clear - Cq;lia).
 assert (Sv:savedCount d0 r0 (S C) (S C/2) (S (QL-S C))=wideMarker d0 r0 QL).
 { rewrite lin3i43_root.saved_last. f_equal. clear - Cq. lia. }
 assert (Pq:0<wideMarker d0 r0 QL) by (apply lin3i43_root.pos_wide;[clear - Cq;lia|exact Zero]).
 assert (Ok:lin3h97_row.rowOK d0 r0 (S C)).
 { destruct (lin3h95_scale.root_lean d0 r0 ka (S C) K (lin3h95_root.root_sizeL ka 3) (lin3h95_root.root_lam ka 3)
     (lin3h95_root.root_kap ka 3) pl0 (proj2 (lin3h70_root.bottom_readyL true ka K)) ltac:(clear - Big;lia)) as (_ & HA & HB & HC).
   split;[|exact (conj (lin3e695_base.root_lined ka K) (conj HA (conj HB HC)))].
   rewrite (lin3h95_root.root_size ka 3). unfold Pnx.
   pose proof (proj1 (lin3e707_token.large_scale ka ltac:(clear - K;lia))) as B. unfold PK. clear - B. lia. }
 split;[|rewrite Et,Sv;exact Pq].
 unfold lin3x11_rowm.rowGuardM. cbv zeta. rewrite Et,Sv.
 split;[unfold lin3f10_guard.rOK;clear;lia|]. split;[unfold lin3f10_guard.rOK;clear;lia|].
 split;[exact (proj1 Ok)|]. split;[intros _;exact Ok|]. split;[exact Sw|].
 split;[exact (lin3e725_tag.emitted_tags d0 r0 QL pl0)|].
 split;[destruct (wideMarker d0 r0 QL);[exact I|destruct fr;[exact I|exact I|congruence]]|].
 assert (Ag:lin3i42_link.gapsG (fr,3) (wideMarker d0 r0 QL)=(fr,3)).
 { destruct (wideMarker d0 r0 QL);[reflexivity|]. destruct fr;[reflexivity|reflexivity|congruence]. }
 split;[intros _;rewrite Ag;split;[reflexivity|exact Nf]|].
 split;[exact Lo|exact Hi].
Qed.
End Guard.
Lemma early_at (v j:nat) : 2<=v -> v<C -> j=markerAt 2 v ->
 lin3e722_price.earlyPrice P0 (lin3e257_gate.outR d0 (@due true ka v) j).
Proof. intros L U ->. exact (lin3h99_price.early_gen ka v K L (proj1 LR v U)). Qed.
Theorem refund_three : (4*p4 (Pnx P0)<=Z.of_N H0<=32*p4 (Pnx P0))%Z /\ (Z.of_N H0 mod 4=3)%Z.
Proof.
 destruct (lin3h99_price.tops (2*m+4)) as (T1 & T2 & T3 & _).
 exact (lin3h99_price.refund_gen ka (2*m+4) (lin3i43_rslot.reg_rootG ka K) (lin3i43_rslot.four_rootG ka)
   (early_at (2*(2*m+4)+1) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T1)
   (early_at (2*(2*m+4)+2) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T2)
   (early_at (2*(2*m+4)+3) (S (S (2*m+4))) ltac:(clear;lia) ltac:(clear;lia) T3)).
Qed.
Hypothesis Band : (8*4^Z.of_nat P0<x0<=9*4^Z.of_nat P0)%Z.
Lemma big_p : 976<=P0.
Proof. exact (proj1 (lin3e38_lvl.regPL ka 1 ltac:(clear - K;lia))). Qed.
Theorem lean_fall : lin3e716_rear.fall d0 x0=P0-1.
Proof.
 unfold lin3e716_rear.fall. change (dP d0) with P0. rewrite lin3e108_end.UKg_C.
 pose proof class_x as (X1 & X2).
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
 pose proof class_x as (X1 & X2). pose proof refund_three as (Hb & Hm). pose proof big_p as B.
 pose proof (lin3e717_paid.toll_digit ka K) as T4.
 assert (X4:(x0 mod 4=3)%Z) by (apply lin3e725_tag.plain_digit;[exact pl0|rewrite mark_c;clear;lia]).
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
