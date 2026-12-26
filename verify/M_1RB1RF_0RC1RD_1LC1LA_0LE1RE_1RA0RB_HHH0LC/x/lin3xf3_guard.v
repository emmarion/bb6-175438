
From L3 Require lin3ex6_open lin3ex6_mid lin3ex6_tie lin3x21_open.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_div lin3e257_measured lin3e259_index lin3e267_class lin3e288_reserve lin3e34_tr lin3e35_kap lin3e41_fin lin3e41_tow lin3e42_fast lin3e512_turn lin3e514_deficit lin3e525_tick lin3e573_order lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_head lin3e675_zero lin3e695_base lin3e707_token lin3e714_train lin3e716_iter lin3e725_tag lin3e735_plain lin3e93_sweep lin3e9_unit lin3f10_guard lin3f27_link lin3h15_e504_hist lin3h15_e505_pay lin3h16_e507_seq lin3h17_e512_turn lin3h17_e546_gate lin3h32_line lin3h36_four lin3h40_route lin3h42_rect lin3h51_adm lin3h70_root lin3h92_meter lin3h95_root lin3h95_scale lin3h97_row lin3h99_price lin3i42_link lin3i43_root lin3v13_link lin3v13_scan lin3x07_lend lin3x08_ready lin3x93_wide lin3xf3_root.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3f10_guard lin3e221_loop lin3e93_sweep lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e288_reserve lin3e42_fast lin3e525_tick lin3h15_e505_pay lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h36_four lin3h42_rect lin3h51_adm lin3h40_route.
Local Open Scope nat_scope.
Local Notation ka9 := (level 5).
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation d9 := (lin3e41_fin.d3K (level 5) 0 0 0).
Local Notation d5 := (lin3e267_class.d5K (level 5) 0 0 0).
Local Notation e6 := (towerD (level 5) 3 0 0 0).
Local Notation e7 := (towerD (level 5) 4 0 0 0).
Local Notation P4 := (Pnx up9).
Local Notation P5 := (Pnx (Pnx up9)).
Local Notation P6 := (Pnx (Pnx (Pnx up9))).
Local Notation P7 := (Pnx (Pnx (Pnx (Pnx up9)))).
Local Notation e3 := (e4 (level 5) 0).
Local Notation lv := lin3e34_tr.lvOf.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Notation ladderG := lin3h32_line.ladderG.
Local Notation KVk := lin3e93_sweep.KV.
Local Notation KEk := lin3e93_sweep.KE.
Local Notation K1k := lin3e93_sweep.K1.
Local Notation carriesR := lin3h40_route.carriesR.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation w8 := (towerD (level 5) 5 0 0 0).
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation APz := lin3e9_unit.AP.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Local Notation p4 := lin3e93_sweep.p4.
Local Open Scope nat_scope.
Local Transparent lin3e675_zero.fitsRow.
Section Line.
Variables (n C L:nat) (v0:lin3e257_budget.fields).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Hypothesis K : 7<=ka.
Hypothesis Ready : lin3x08_ready.rootReady n (S C).
Hypothesis Odd : C mod 2=1.
Hypothesis Cap : (valueAt d0 r0 C (markerAt 2 C)<=APz (dP d0))%Z.
Hypothesis Late : S C<=L.
Hypothesis Zero : (valueAt d0 r0 L 0<=APz (dP d0))%Z.
Hypothesis Big : 2*(8*ka+64)<=C.
Hypothesis Slot : lin3i42_link.botOKG (dP d0) (FE,3) v0.
Lemma pl0 : lin3e725_tag.plainRow d0 r0. Proof.
 split;[exact (proj1 (lin3h70_root.bottom_readyL true ka K))|]. split.
 - rewrite (lin3h95_root.root_size ka 3). apply Nat.mod_divide;[clear;lia|]. exists (PK ka+2). unfold Pnx. clear. lia.
 - intro x. rewrite (lin3h95_root.root_lam ka 3),(lin3h95_root.root_kap ka 3). exact (lin3e735_plain.tier_residue ka 0 K x).
Qed.
Lemma C0 : 0<C. Proof. clear - Big. lia. Qed.
Lemma mark_h : markerAt 2 C=S (C/2) /\ S (C/2)<=C /\ markerAt 2 (S C)=S (C/2).
Proof.
 unfold lin3e259_index.markerAt. pose proof (Nat.div_mod_eq C 2) as E. rewrite Odd in E. pose proof C0 as P.
 assert (A:(C+1)/2=S (C/2)) by (symmetry;apply (Nat.div_unique _ 2 _ 0);clear - E;lia).
 assert (B:(S C+1)/2=S (C/2)) by (symmetry;apply (Nat.div_unique _ 2 _ 1);clear - E;lia).
 split;[exact A|]. split;[clear - E P Odd;lia|exact B].
Qed.
Lemma mark_s : markerAt 2 (S C)=S (C/2). Proof. exact (proj2 (proj2 mark_h)). Qed.
Lemma under_all j : j<=C/2 -> (valueAt d0 r0 C j<=APz (dP d0))%Z.
Proof.
 intro J. destruct mark_h as (A & B & _). pose proof Cap as X. rewrite A in X. destruct (lin3h70_root.bottom_readyL true ka K) as [V _].
 refine (Z.le_trans _ _ _ (lin3e573_order.mark_order d0 r0 C j C (S (C/2)) (proj1 V) (proj1 (proj2 (proj2 V))) _ B (le_n _) _) X);clear - J B;lia.
Qed.
Lemma pos_all a : a<=L-S C -> 0<wideMarker d0 r0 (S C+a).
Proof.
 intro Le. destruct Ready as (_ & Keep & _). destruct (lin3h70_root.bottom_readyL true ka K) as [V A].
 assert (Pq:0<wideMarker d0 r0 L) by (apply lin3i43_root.pos_wide;[clear - Late Big;lia|exact Zero]).
 destruct (Keep a) as (_ & _ & Fo & _).
 pose proof (proj2 (lin3e663_drift.drift d0 r0 (S C+a) 0 (L-(S C+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I0.
 replace (S C+a+(L-(S C+a))) with L in I0 by (clear - Le Late;lia). clear - I0 Pq. lia.
Qed.
Theorem root_layers : lin3v13_scan.guardsV d0 r0 (S C) (markerAt 2 (S C)) (S (L-S C)).
Proof.
 destruct Ready as (_ & Keep & _). destruct (lin3h70_root.bottom_readyL true ka K) as [V A].
 intros a J. cbv zeta.
 split;[exact (pos_all a ltac:(clear - J;lia))|]. split;[exact (Keep a)|]. split.
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + rewrite Nat.add_0_r,mark_s. pose proof (proj1 (proj2 mark_h)) as Hh.
     apply lin3e725_tag.tags_before;[exact pl0|pose proof C0 as Cp;clear - Hh Cp;lia|]. intros j Hj. exact (under_all j ltac:(clear - Hj;lia)).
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
     change (lin3e663_rate.retreat 0) with 17 in Dn. pose proof (pos_all (S a) ltac:(clear - J;lia)) as Z.
     rewrite (Nat.add_succ_r (S C) a) in Z |- *. clear - Dn Z. lia.
Qed.
Theorem third_guard (fr:lin3f27_link.front) lo hi : fr<>FV ->
 Pnx (dP d0)+39<=lo -> hi+lin3f27_link.rowGrow d0 r0 (S C) (S L)+3<=lin3e714_train.limit (dP d0) ->
 lin3v13_link.rowGuardV 9 d0 r0 (S C) (markerAt 2 (S C)) (S L) v0 (fr,3) lo hi /\
 0<savedCount d0 r0 (S C) (markerAt 2 (S C)) (S L-S C).
Proof.
 intros Nf Lo Hi. pose proof root_layers as Sw.
 assert (Et:S L-S C=S (L-S C)) by (clear - Late;lia).
 assert (Sv:savedCount d0 r0 (S C) (markerAt 2 (S C)) (S (L-S C))=wideMarker d0 r0 L).
 { rewrite lin3i43_root.saved_last. f_equal. clear - Late. lia. }
 assert (Pq:0<wideMarker d0 r0 L) by (apply lin3i43_root.pos_wide;[clear - Late Big;lia|exact Zero]).
 assert (Ok:lin3h97_row.rowOK d0 r0 (S C)).
 { destruct (lin3h95_scale.root_lean d0 r0 ka (S C) K (lin3h95_root.root_sizeL ka 3) (lin3h95_root.root_lam ka 3)
     (lin3h95_root.root_kap ka 3) pl0 (proj2 (lin3h70_root.bottom_readyL true ka K)) ltac:(clear - Big;lia)) as (_ & HA & HB & HC).
   split;[|exact (conj (lin3e695_base.root_lined ka K) (conj HA (conj HB HC)))].
   rewrite (lin3h95_root.root_size ka 3). unfold Pnx.
   pose proof (proj1 (lin3e707_token.large_scale ka ltac:(clear - K;lia))) as B. unfold PK. clear - B. lia. }
 split;[|rewrite Et,Sv;exact Pq].
 unfold lin3v13_link.rowGuardV. cbv zeta. rewrite Et,Sv.
 split;[unfold lin3f10_guard.rOK;clear;lia|]. split;[unfold lin3f10_guard.rOK;clear;lia|].
 split;[exact (proj1 Ok)|]. split;[intros _;exact Ok|]. split;[exact Sw|].
 split;[exact (lin3e725_tag.emitted_tags d0 r0 L pl0)|].
 split;[destruct (wideMarker d0 r0 L);[exact I|destruct fr;[exact I|exact I|congruence]]|].
 assert (Ag:lin3i42_link.gapsG (fr,3) (wideMarker d0 r0 L)=(fr,3)).
 { destruct (wideMarker d0 r0 L);[reflexivity|]. destruct fr;[reflexivity|reflexivity|congruence]. }
 split;[intros _;rewrite Ag;split;[reflexivity|exact Nf]|].
 split;[exact Slot|]. split;[exact Lo|exact Hi].
Qed.
End Line.
Section Slot.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation D := (2*m+4+2).
Local Notation xC := (@lin3h15_e505_pay.exitPay true ka (2*D+3) (S (S D))).
Hypothesis K : 7<=ka.
Hypothesis Lim : forall Q,Q<2*D+3 -> RLt ka Q.
Hypothesis Wide : (0<=xC /\ 2*xC<=11*4^Z.of_nat up)%Z.
Theorem third_slot : lin3i42_link.botOKG (dP (lin3e257_measured.lowD ka 3)) (FE,3) (lin3xf3_root.thirdRow n m) /\ lin3x07_lend.frontV (lin3xf3_root.thirdRow n m)=(FE,3).
Proof.
 assert (R:lin3e42_fast.RegA up) by exact (lin3e42_fast.regA_PL ka 1 ltac:(clear - K;lia)).
 assert (P4:up mod 4=0) by (apply Nat.mod_divide;[discriminate|];exists (PK ka+2);unfold upperP,Pnx;clear;lia).
 assert (M1:lin3e259_index.markerAt 2 (2*D+1)=S D) by (unfold lin3e259_index.markerAt;symmetry;apply (Nat.div_unique _ 2 _ 0);clear;lia).
 assert (M2:lin3e259_index.markerAt 2 (2*D+2)=S D) by (unfold lin3e259_index.markerAt;symmetry;apply (Nat.div_unique _ 2 _ 1);clear;lia).
 pose proof (lin3h99_price.early_gen ka (2*D+1) K ltac:(clear;lia) (Lim (2*D+1) ltac:(clear;lia))) as B1. rewrite M1 in B1.
 pose proof (lin3h99_price.early_gen ka (2*D+2) K ltac:(clear;lia) (Lim (2*D+2) ltac:(clear;lia))) as B2. rewrite M2 in B2.
 assert (Dg:(xC mod 4=3)%Z).
 { rewrite <-(lin3xf3_root.third_price n m K). apply (lin3e725_tag.plain_digit _ _ _ _ (pl0 n K)). clear. lia. }
 pose proof (lin3x93_wide.wide_bandW up _ _ xC R P4 B1 B2 (conj (proj1 Wide) (conj (proj2 Wide) Dg))) as W.
 pose proof (lin3x93_wide.rich_taggedW _ _ W) as T.
 split;[|reflexivity]. unfold lin3xf3_root.thirdRow,startRow. cbn [lin3i42_link.botOKG]. split;[|exact I].
 change (dP (lin3e257_measured.lowD ka 3)) with up.
 replace (@lin3h17_e512_turn.refund true ka D) with (Z.to_N (lin3e257_div.token up xC (@lin3h16_e507_seq.fee true ka D)-2)) by (change (@lin3h17_e512_turn.refund true ka D) with (Z.to_N (lin3e257_div.token up xC (@lin3h16_e507_seq.fee true ka D))-2)%N;clear;lia).
 exact T.
Qed.
End Slot.
