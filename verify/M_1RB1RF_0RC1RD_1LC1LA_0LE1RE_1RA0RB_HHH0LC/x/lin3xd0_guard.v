
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e259_index lin3e267_class lin3e288_reserve lin3e34_tr lin3e35_kap lin3e38_fin lin3e39_sz lin3e41_fin lin3e41_tow lin3e42_fast lin3e514_deficit lin3e525_tick lin3e573_order lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_head lin3e669_align lin3e675_zero lin3e695_base lin3e707_token lin3e714_train lin3e716_iter lin3e725_tag lin3e735_plain lin3e772_index lin3e93_sweep lin3e9_unit lin3f10_guard lin3f27_fold lin3f27_link lin3h15_e504_hist lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate lin3h32_line lin3h36_four lin3h40_route lin3h42_rect lin3h51_adm lin3h70_root lin3h92_meter lin3h95_root lin3h95_scale lin3h97_row lin3i42_link lin3i43_root lin3v13_scan lin3x03_mid lin3x11_rowm lin3x17_rootq lin3xd0_debris lin3xd0_room lin3xd0_root.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_fin.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3f10_guard lin3e221_loop lin3e93_sweep lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e288_reserve lin3e42_fast lin3e525_tick lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate.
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
Local Notation tollL := lin3e227_upper.tollL.
Local Notation FV := lin3f27_link.FV.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Section Short.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation QL := (lastTurnL ka).
Local Notation C := (lin3x03_mid.cutDate m 3).
Local Notation P0 := (upperP ka).
Local Notation x0 := (valueAt d0 r0 C (markerAt 2 C)).
Hypothesis K : 7<=ka.
Hypothesis LR : lin3xd0_root.shortRootAt n m.
Lemma pl0 : lin3e725_tag.plainRow d0 r0.
Proof.
 split;[exact (proj1 (lin3h70_root.bottom_readyL true ka K))|]. split.
 - rewrite (lin3h95_root.root_size ka 3). apply Nat.mod_divide;[clear;lia|]. exists (PK ka+2). unfold Pnx. clear. lia.
 - intro x. rewrite (lin3h95_root.root_lam ka 3),(lin3h95_root.root_kap ka 3). exact (lin3e735_plain.tier_residue ka 0 K x).
Qed.
Lemma cap_x : (x0<=APz (dP d0))%Z.
Proof. exact (proj1 (proj2 (proj2 (proj2 LR)))). Qed.
Lemma mark_c : markerAt 2 C=2*m+8.
Proof. unfold lin3e259_index.markerAt,lin3x03_mid.cutDate. symmetry. apply (Nat.div_unique _ 2 (2*m+8) 0);clear;lia. Qed.
Lemma half_s : S C/2=2*m+8.
Proof. unfold lin3x03_mid.cutDate. symmetry. apply (Nat.div_unique _ 2 (2*m+8) 0);clear;lia. Qed.
Lemma short_prices : forall j,j<2*m+8 -> (valueAt d0 r0 C j<=APz (dP d0))%Z.
Proof.
 intros j Hj. pose proof (proj1 pl0) as V. pose proof V as (D & _ & Cap & _).
 refine (Z.le_trans _ _ _ _ cap_x). rewrite mark_c.
 exact (lin3e573_order.mark_order d0 r0 C j C (2*m+8) D Cap ltac:(clear - Hj;unfold lin3x03_mid.cutDate;lia) ltac:(unfold lin3x03_mid.cutDate;clear;lia) (le_n _) ltac:(clear - Hj;lia)).
Qed.
Section Guard.
Hypothesis Zero : (valueAt d0 r0 QL 0<=APz (dP d0))%Z.
Hypothesis Big : 2*(8*ka+64)<=C.
Theorem short_layers : S C<QL /\ lin3v13_scan.guardsV d0 r0 (S C) (S C/2) (S (QL-S C)).
Proof.
 destruct (lin3xd0_root.short_ready n m K LR) as (_ & Keep & Late). split;[exact Late|].
 destruct (lin3h70_root.bottom_readyL true ka K) as [V A].
 assert (Pq:0<wideMarker d0 r0 QL) by (apply lin3i43_root.pos_wide;[clear - Late;lia|exact Zero]).
 assert (Pos:forall a,a<=QL-S C -> 0<wideMarker d0 r0 (S C+a)).
 { intros a Le. destruct (Keep a) as (_ & _ & Fo & _).
   pose proof (proj2 (lin3e663_drift.drift d0 r0 (S C+a) 0 (QL-(S C+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I0.
   replace (S C+a+(QL-(S C+a))) with QL in I0 by (clear - Le Late;lia). clear - I0 Pq. lia. }
 intros a J. cbv zeta.
 split;[exact (Pos a ltac:(clear - J;lia))|]. split;[exact (Keep a)|]. split.
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + rewrite Nat.add_0_r,half_s. apply lin3e725_tag.tags_before;[exact pl0|unfold lin3x03_mid.cutDate;clear;lia|].
     exact short_prices.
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
Theorem short_guard (fr:lin3f27_link.front) lo hi : fr<>FV ->
 Pnx (dP d0)+39<=lo -> hi+lin3f27_link.rowGrow d0 r0 (S C) (S QL)+3<=lin3e714_train.limit (dP d0) ->
 lin3x11_rowm.rowGuardM 9 d0 r0 (S C) (S C/2) (S QL) (fr,3) lo hi /\
 0<savedCount d0 r0 (S C) (S C/2) (S QL-S C).
Proof.
 intros Nf Lo Hi. destruct short_layers as (Cq & Sw).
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
Hypothesis RoomB : (15*lin3e772_index.chargeAt P0 (lin3xd0_root.contactX n m)<=396*4^Z.of_nat P0)%Z.
Theorem short_debris : exists Gc Gt g1 gf,lin3xd0_debris.shortOK P0 Gc Gt g1 gf /\
 forall ws X,lin3xd0_root.shortRear n m ws X=lin3xd0_debris.shortGaps P0 Gc Gt g1 gf (lin3f27_fold.rowsRuns ws X).
Proof.
 pose proof LR as (Lim & Over & Band & Cap & Late).
 assert (RA:lin3e42_fast.RegA P0) by exact (lin3e42_fast.regA_PL ka 1 ltac:(clear - K;lia)).
 assert (M4:P0 mod 4=0) by exact (proj1 (proj2 pl0)).
 assert (Ch:lin3e39_sz.ChSz P0) by exact (lin3e39_sz.chPL ka 1 ltac:(clear - K;lia)).
 assert (Lm:forall Q,Q<=4*m+14 -> RLt ka Q) by (intros Q H;apply Lim;unfold lin3x03_mid.cutDate;clear - H;lia).
 pose proof (lin3x17_rootq.root_slot n m K Lm) as (Sl & _).
 assert (Er:lin3x03_mid.cutRow n m 3=@lin3h16_e512_turn.lastRow true (level n) (2*m+4+2) (@lin3h17_e512_turn.refund true (level n) (2*m+4))) by exact (lin3xd0_root.short_row3 n m).
 rewrite Er,(lin3h16_e512_turn.last_shape (level n) (2*m+4+2)) in Sl.
 destruct Sl as (_ & _ & _ & Pb & _ & Rb).
 assert (Lim':forall Q,Q<2*(2*m+4+2)+3 -> RLt ka Q) by exact Lim.
 pose proof (lin3xd0_root.short_pay n m K Lim' (2*(2*m+4+2)+1) (S (2*m+4+2)) ltac:(clear;lia) ltac:(clear;lia)
   ltac:(unfold lin3e259_index.markerAt;apply (Nat.div_unique _ 2 _ 0);clear;lia)) as Eb.
 pose proof (lin3xd0_root.short_pay n m K Lim' (2*(2*m+4+2)+2) (S (2*m+4+2)) ltac:(clear;lia) ltac:(clear;lia)
   ltac:(unfold lin3e259_index.markerAt;apply (Nat.div_unique _ 2 _ 1);clear;lia)) as Ec.
 assert (Dg:(lin3xd0_root.contactX n m mod 4=3)%Z).
 { unfold lin3xd0_root.contactX. cbv zeta. apply lin3e725_tag.plain_digit;[exact pl0|]. rewrite mark_c. unfold lin3x03_mid.cutDate. clear. lia. }
 assert (X0:(0<=lin3xd0_root.contactX n m)%Z).
 { pose proof (proj1 pl0) as V. pose proof (lin3e669_align.floor_value _ _ C (markerAt 2 C) V ltac:(rewrite mark_c;unfold lin3x03_mid.cutDate;clear;lia)) as H.
   change (lin3e38_fin.lo2K ka<=lin3xd0_root.contactX n m)%Z in H. unfold lin3e38_fin.lo2K in H. revert H. generalize (lin3xd0_root.contactX n m). clear. intros. lia. }
 do 4 eexists. split.
 - exact (lin3xd0_room.short_gaps P0 (lin3xd0_root.contactX n m) _ _ _ RA Ch M4 Eb Ec X0 Dg (proj1 Band) RoomB Pb Rb).
 - intros ws X. reflexivity.
Qed.
End Short.
