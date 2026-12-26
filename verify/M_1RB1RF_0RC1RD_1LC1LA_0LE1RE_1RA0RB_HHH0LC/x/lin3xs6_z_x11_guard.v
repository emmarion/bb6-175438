(* lin3xs6_z_x11_guard: lin3x11_guard WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x11_guard. *)
From L3 Require lin3d25_window lin3e108_end lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_gate lin3e257_measured lin3e259_index lin3e27_geo lin3e288_reserve lin3e305_room lin3e35_kap lin3e38_lvl lin3e41_tow lin3e42_fast lin3e512_turn lin3e514_deficit lin3e525_tick lin3e555_order lin3e573_order lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_head lin3e675_zero lin3e695_base lin3e707_token lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e717_paid lin3e722_price lin3e725_tag lin3e735_plain lin3e93_sweep lin3e9_inv lin3e9_unit lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3h15_e504_hist lin3h17_e512_turn lin3h17_e546_gate lin3h70_root lin3h78_wide lin3h92_meter lin3h95_root lin3h95_scale lin3h97_row lin3h98_mass lin3h99_price lin3i42_link lin3xs6_z_i42_link lin3i43_root lin3i43_rslot lin3s6_kd lin3v13_scan lin3xs6_z_v13_scan lin3w09_rect lin3x03_quiet lin3x08_ready lin3xs6_z_x08_ready lin3x10_good lin3x10_leanroot lin3x10_mergeroot lin3x11_debok lin3x11_debris lin3xs6_z_x11_debris lin3x11_rowm lin3xs6_z_x11_rowm.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e27_geo.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3d25_window lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e9_inv lin3f10_guard lin3xs6_z_f10_guard lin3e221_loop lin3e93_sweep lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e42_fast lin3e525_tick lin3h17_e512_turn lin3h17_e546_gate.
From L3 Require Import lin3x11_guard.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation P4 := (Pnx up9).
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation APz := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation FV := lin3f27_link.FV.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Local Open Scope nat_scope.
Local Transparent lin3e675_zero.fitsRow.
Section Miss.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation QL := (lastTurnL ka).
Local Notation C := (4*m+13).
Local Notation P0 := (upperP ka).
Local Notation x0 := (valueAt d0 r0 C (markerAt 2 C)).
Hypothesis K : 7<=ka.
Hypothesis HD : ka<=16*m+43.
Hypothesis MR : lin3x10_good.mergeRootW n m.
Lemma k7 : 7<=ka. Proof. exact K. Qed.
Lemma Ready : lin3x08_ready.rootReady n (S C).
Proof. replace (S C) with (4*m+14) by (clear;lia). exact (lin3x10_good.mergeW_ready n m K HD MR). Qed.
Lemma pl0 : lin3e725_tag.plainRow d0 r0.
Proof.
 split;[exact (proj1 (lin3h70_root.bottom_readyL true ka k7))|]. split.
 - rewrite (lin3h95_root.root_size ka 3). apply Nat.mod_divide;[clear;lia|]. exists (PK ka+2). unfold Pnx. clear. lia.
 - intro x. rewrite (lin3h95_root.root_lam ka 3),(lin3h95_root.root_kap ka 3). exact (lin3e735_plain.tier_residue ka 0 k7 x).
Qed.
Lemma class_x : (APz P0<x0<tollL P0)%Z.
Proof. exact (proj1 (proj2 (proj2 (proj2 MR)))). Qed.
Lemma mark_c : markerAt 2 C=2*m+7.
Proof. unfold lin3e259_index.markerAt. replace (C+1) with ((2*m+7)*2) by (clear;lia). rewrite Nat.div_mul by (clear;lia). clear. lia. Qed.
Lemma mark_s : markerAt 2 (S C)=2*m+7.
Proof. unfold lin3e259_index.markerAt. rewrite <-(Nat.div_unique (S C+1) 2 (2*m+7) 1) by (clear;lia). clear. lia. Qed.
Lemma first_prices : forall j,j<2*m+7 -> (valueAt d0 r0 C j<=APz (dP d0))%Z.
Proof.
 intros j Hj. pose proof (proj1 pl0) as V. pose proof V as (D & _ & Cap & _).
 pose proof class_x as (X1 & X2). rewrite mark_c in X1,X2.
 pose proof (lin3x10_mergeroot.toll_three P0 (lin3e38_lvl.regPL ka 1 ltac:(clear - K;lia))) as T3.
 pose proof (lin3h98_mass.ap_low P0 (lin3e38_lvl.regPL ka 1 ltac:(clear - K;lia))) as Al.
 assert (A0:(0<=APz P0)%Z).
 { pose proof (Z.pow_le_mono_r 4 2 (Z.of_nat P0) ltac:(clear;lia)) as W. change (4^2)%Z with 16%Z in W.
   specialize (W ltac:(unfold upperP,Pnx;clear;lia)). clear - W Al. lia. }
 assert (T:(3*valueAt d0 r0 C (2*m+6)<=valueAt d0 r0 C (S (2*m+6)))%Z).
 { apply third_marker;[exact D|rewrite (lin3h95_root.root_kap ka 3);exact (lin3e305_room.kap_all ka 0 ltac:(clear - K;lia))|rewrite (lin3h95_root.root_lam ka 3);vm_compute;discriminate|clear;lia|].
   replace (S (2*m+6)) with (2*m+7) by (clear;lia). clear - X1 A0. lia. }
 replace (S (2*m+6)) with (2*m+7) in T by (clear;lia).
 pose proof (lin3e573_order.mark_order d0 r0 C j C (2*m+6) D Cap ltac:(clear - Hj;lia) ltac:(clear;lia) (le_n _) ltac:(clear - Hj;lia)) as O.
 change (dP d0) with P0. clear - O T X2 T3. lia.
Qed.
Section Guard.
Hypothesis Zero : (valueAt d0 r0 QL 0<=APz (dP d0))%Z.
Hypothesis Big : 2*(8*ka+64)<=C.
Theorem merge_layers : S C<QL /\ lin3v13_scan.guardsV d0 r0 (S C) (markerAt 2 (S C)) (S (QL-S C)).
Proof.
 destruct Ready as (_ & Keep & Late). split;[exact Late|].
 destruct (lin3h70_root.bottom_readyL true ka k7) as [V A].
 assert (Pq:0<wideMarker d0 r0 QL) by (apply lin3i43_root.pos_wide;[clear - Late;lia|exact Zero]).
 assert (Pos:forall a,a<=QL-S C -> 0<wideMarker d0 r0 (S C+a)).
 { intros a Le. destruct (Keep a) as (_ & _ & Fo & _).
   pose proof (proj2 (lin3e663_drift.drift d0 r0 (S C+a) 0 (QL-(S C+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I0.
   replace (S C+a+(QL-(S C+a))) with QL in I0 by (clear - Le Late;lia). clear - I0 Pq. lia. }
 intros a J. cbv zeta.
 split;[exact (Pos a ltac:(clear - J;lia))|]. split;[exact (Keep a)|]. split.
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + rewrite Nat.add_0_r,mark_s. apply lin3e725_tag.tags_before;[exact pl0|clear;lia|].
     exact first_prices.
   + rewrite Nat.add_succ_r. exact (lin3e725_tag.emitted_tags d0 r0 (S C+a) pl0).
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + right. split;[reflexivity|]. rewrite Nat.add_0_r.
     destruct (Keep 0) as (_ & Fit & _). cbn [lin3e716_iter.savedCount] in Fit. rewrite Nat.add_0_r in Fit.
     unfold lin3e675_zero.fitsRow,lin3e664_head.pays in Fit. cbv zeta in Fit.
     destruct Fit as [X|[X Y]];[left;exact X|].
     destruct (Nat.lt_ge_cases (wideMarker d0 r0 (S C)) (markerAt 2 (S C))) as [Lt|Ge];[left;exact Lt|right].
     split;[apply Nat.le_antisymm;assumption|exact Y].
   + left. left. destruct (Keep a) as (_ & _ & Fo & _).
     pose proof (proj2 (lin3e663_drift.next_bar d0 r0 (S C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
     change (lin3e663_rate.retreat 0) with 17 in Dn. pose proof (Pos (S a) ltac:(clear - J;lia)) as Z.
     rewrite (Nat.add_succ_r (S C) a) in Z |- *. clear - Dn Z. lia.
Qed.
Theorem merge_guard (fr:lin3f27_link.front) lo hi : fr<>FV ->
 Pnx (dP d0)+39<=lo -> hi+lin3f27_link.rowGrow d0 r0 (S C) (S QL)+3<=lin3e714_train.limit (dP d0) ->
 lin3xs6_z_x11_rowm.rowGuardM 9 d0 r0 (S C) (markerAt 2 (S C)) (S QL) (fr,3) lo hi /\
 0<savedCount d0 r0 (S C) (markerAt 2 (S C)) (S QL-S C).
Proof.
 intros Nf Lo Hi. destruct merge_layers as (Cq & Sw).
 assert (Et:S QL-S C=S (QL-S C)) by (clear - Cq;lia).
 assert (Sv:savedCount d0 r0 (S C) (markerAt 2 (S C)) (S (QL-S C))=wideMarker d0 r0 QL).
 { rewrite lin3i43_root.saved_last. f_equal. clear - Cq. lia. }
 assert (Pq:0<wideMarker d0 r0 QL) by (apply lin3i43_root.pos_wide;[clear - Cq;lia|exact Zero]).
 assert (Ok:lin3h97_row.rowOK d0 r0 (S C)).
 { destruct (lin3h95_scale.root_lean d0 r0 ka (S C) k7 (lin3h95_root.root_sizeL ka 3) (lin3h95_root.root_lam ka 3)
     (lin3h95_root.root_kap ka 3) pl0 (proj2 (lin3h70_root.bottom_readyL true ka k7)) ltac:(clear - Big;lia)) as (_ & HA & HB & HC).
   split;[|exact (conj (lin3e695_base.root_lined ka k7) (conj HA (conj HB HC)))].
   rewrite (lin3h95_root.root_size ka 3). unfold Pnx.
   pose proof (proj1 (lin3e707_token.large_scale ka ltac:(clear - K;lia))) as B. unfold PK. clear - B. lia. }
 split;[|rewrite Et,Sv;exact Pq].
 unfold lin3xs6_z_x11_rowm.rowGuardM. cbv zeta. rewrite Et,Sv.
 split;[unfold lin3xs6_z_f10_guard.rOK;clear;lia|]. split;[unfold lin3xs6_z_f10_guard.rOK;clear;lia|].
 split;[exact (proj1 Ok)|]. split;[intros _;exact Ok|]. split;[exact Sw|].
 split;[exact (lin3e725_tag.emitted_tags d0 r0 QL pl0)|].
 split;[destruct (wideMarker d0 r0 QL);[exact I|destruct fr;[exact I|exact I|congruence]]|].
 assert (Ag:lin3i42_link.gapsG (fr,3) (wideMarker d0 r0 QL)=(fr,3)).
 { destruct (wideMarker d0 r0 QL);[reflexivity|]. destruct fr;[reflexivity|reflexivity|congruence]. }
 split;[intros _;rewrite Ag;split;[reflexivity|exact Nf]|].
 split;[exact Lo|exact Hi].
Qed.
End Guard.
End Miss.
