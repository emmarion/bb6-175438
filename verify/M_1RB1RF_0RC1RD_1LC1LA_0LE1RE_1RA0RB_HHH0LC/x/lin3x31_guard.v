From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_gate lin3e257_measured lin3e259_index lin3e27_merge lin3e35_kap lin3e38_lvl lin3e38_sz lin3e41_tow lin3e42_fast lin3e512_turn lin3e573_order lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_head lin3e675_zero lin3e695_base lin3e707_token lin3e714_train lin3e716_iter lin3e722_cap lin3e725_tag lin3e735_fee lin3e735_plain lin3e93_sweep lin3e9_unit lin3f10_guard lin3f27_link lin3f54_fee lin3h15_e504_hist lin3h17_e512_turn lin3h17_e546_gate lin3h68_root lin3h70_root lin3h95_root lin3h95_scale lin3h97_row lin3h99_nine lin3h99_price lin3i42_link lin3i43_root lin3v13_link lin3v13_scan lin3v15_empty lin3x03_mid lin3x07_lend lin3x08_ready lin3x10_leanroot lin3x10_root lin3x14_rootg lin3x15_rootz lin3x31_empty.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e27_merge.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3f10_guard lin3e221_loop lin3e93_sweep lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e42_fast lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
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
Lemma held_range n C : 7<=level n -> lin3h68_root.firstOverL true (level n) C -> lin3h68_root.rootEmptyL true (level n) C ->
 (0<=valueAt (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) C (markerAt 2 C)<=APz (upperP (level n)))%Z.
Proof.
 intros K F [_ X]. split;[|exact X].
 pose proof (lin3x08_ready.spentL true (level n) C K F) as Sp. cbv zeta in Sp.
 destruct (lin3h70_root.bottom_readyL true (level n) K) as [_ Rap]. destruct Rap as (_ & _ & M0 & _).
 clear - Sp M0. lia.
Qed.
Lemma middle_big ka y : 7<=ka -> (0<=y)%Z -> (65*p4 (upperP ka)+4<=Z.of_N (lin3e735_fee.middleFee (upperP ka) y))%Z.
Proof.
 intros K Y0. pose proof (lin3e42_fast.regA_PL ka 1 ltac:(clear - K;lia)) as RA. change (lin3e42_fast.RegA (upperP ka)) in RA.
 pose proof (lin3e722_cap.og_full (upperP ka) RA) as O. cbv zeta in O.
 pose proof (lin3e38_sz.A_big (upperP ka) (proj1 RA)) as Ab.
 unfold lin3e735_fee.middleFee. rewrite lin3x10_leanroot.p4_pow.
 revert Y0 O Ab. generalize (lin3e27_merge.OGc (S (upperP ka)) (KR (upperP ka)) true),(4^Z.of_nat (upperP ka))%Z.
 intros o A Y0 O Ab. rewrite Z2N.id by nia. nia.
Qed.
Section Slots.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Hypothesis K : 7<=ka.
Lemma reg_up : lin3e38_sz.RegSz (upperP ka).
Proof. exact (lin3e38_lvl.regPL ka 1 ltac:(clear - K;lia)). Qed.
Lemma big_up : 128<=upperP ka.
Proof.
 pose proof (proj1 (lin3e707_token.large_scale ka ltac:(clear - K;lia))) as S1. revert S1. unfold upperP,Pnx,PK. generalize (P0K ka). clear. intros. lia.
Qed.
Theorem empty_slot0 : lin3x31_empty.emptyRootAt n m 0 ->
 lin3i42_link.botOKG (dP d0) (FE,3) (lin3x31_empty.emptyRow n m 0) /\ lin3x07_lend.frontV (lin3x31_empty.emptyRow n m 0)=(FV,3).
Proof.
 intros (Lim & Over & Em & _). pose proof (held_range n _ K (conj Lim Over) Em) as X.
 assert (Ec:lin3x03_mid.cutDate m 0=S (4*m+11)) by (unfold lin3x03_mid.cutDate;clear;lia).
 pose proof (proj1 (lin3x15_rootz.root_slot n m K ltac:(intros Q H;apply Lim;rewrite Ec;clear - H;lia))) as Sl.
 unfold lin3x31_empty.emptyRow.
 change (lin3x03_mid.cutRow n m 0) with (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true ka (2*m+4))) in Sl |- *.
 destruct Sl as [T _]. cbn [lin3x31_empty.emptySlot startRow]. rewrite lin3v15_empty.extra_hold. change (dP d0) with (upperP ka) in T |- *.
 revert T X. generalize (@lin3h17_e512_turn.refund true ka (2*m+4)),(valueAt d0 (@lin3h15_e504_hist.due true ka 0) (lin3x03_mid.cutDate m 0) (markerAt 2 (lin3x03_mid.cutDate m 0))).
 intros G x [[G0 G1] Gr] X. pose proof reg_up as R.
 pose proof (lin3f54_fee.next_scale (upperP ka)) as S4. pose proof (lin3e714_train.big_price (upperP ka) big_up) as B.
 assert (Lo:(64*p4 (upperP ka)+4<=Z.of_N G)%Z) by (clear - G0 S4 B;lia).
 destruct (lin3v15_empty.hold_cap (upperP ka) G x R Lo X) as [_ [H0 H1]]. pose proof (lin3v15_empty.hold_res (upperP ka) G x R Lo X) as Hr.
 split.
 - split;[reflexivity|]. split;[discriminate|]. split;[reflexivity|]. unfold lin3i42_link.feeRange. clear - H0 H1 G0 G1 S4 B. lia.
 - unfold lin3x07_lend.frontV. cbn [lin3i42_link.botG fst snd]. rewrite Hr,Gr. reflexivity.
Qed.
Theorem empty_slot2 : lin3x31_empty.emptyRootAt n m 2 ->
 lin3i42_link.botOKG (dP d0) (FE,3) (lin3x31_empty.emptyRow n m 2) /\ lin3x07_lend.frontV (lin3x31_empty.emptyRow n m 2)=(F1,3).
Proof.
 intros (Lim & Over & Em & _). pose proof (held_range n _ K (conj Lim Over) Em) as X.
 assert (Ec:lin3x03_mid.cutDate m 2=S (4*m+13)) by (unfold lin3x03_mid.cutDate;clear;lia).
 assert (Lm:forall Q,Q<=4*m+13 -> RLt ka Q) by (intros Q H;apply Lim;rewrite Ec;clear - H;lia).
 pose proof (proj1 (lin3x14_rootg.root_slot n m K Lm)) as Sl.
 pose proof (lin3h99_price.early_gen ka (2*(2*m+4)+5) K ltac:(clear;lia) (Lm (2*(2*m+4)+5) ltac:(clear;lia))) as [Y0 _].
 replace (markerAt 2 (2*(2*m+4)+5)) with (S ((2*m+4)+2)) in Y0 by (unfold lin3e259_index.markerAt;apply (Nat.div_unique _ 2 _ 0);clear;lia).
 unfold lin3x31_empty.emptyRow. rewrite lin3x14_rootg.root_form,lin3h99_nine.two_adv in Sl |- *.
 cbn [lin3x31_empty.emptySlot]. rewrite lin3v15_empty.extra_hold. change (dP d0) with (upperP ka) in Sl |- *.
 pose proof (middle_big ka _ K Y0) as Big.
 cbn [lin3i42_link.botOKG] in Sl. destruct Sl as (_ & D4 & Ga & Pb & Ch & Rb).
 revert Ga Pb Rb Big X.
 generalize (lin3e735_fee.middleFee (upperP ka) (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due true ka (2*(2*m+4)+5)) (S ((2*m+4)+2)))),
  (valueAt d0 (@lin3h15_e504_hist.due true ka 0) (lin3x03_mid.cutDate m 2) (markerAt 2 (lin3x03_mid.cutDate m 2))).
 intros G x [[G0 G1] Gr] Pb Rb Big X. pose proof reg_up as R.
 pose proof (lin3e714_train.big_price (upperP ka) big_up) as B.
 destruct (lin3v15_empty.hold_cap (upperP ka) G x R ltac:(clear - Big B;lia) X) as [_ [H0 H1]].
 pose proof (lin3v15_empty.hold_res (upperP ka) G x R ltac:(clear - Big B;lia) X) as Hr.
 split;[|reflexivity]. split;[reflexivity|]. split;[reflexivity|].
 split;[|exact (conj Pb (conj Ch Rb))]. split;[clear - H0 H1 Big G1 B;lia|]. rewrite Hr. exact Gr.
Qed.
End Slots.
Local Transparent lin3e675_zero.fitsRow.
Section Line.
Variables (n C L:nat) (v0:lin3e257_budget.fields).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Hypothesis K : 7<=ka.
Hypothesis Ready : lin3x08_ready.rootReady n (S C).
Hypothesis Empty : lin3h68_root.rootEmptyL true ka C.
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
Lemma mark_s : markerAt 2 (S C)=S (C/2).
Proof. exact (lin3x31_empty.mark_next C (proj1 Empty)). Qed.
Lemma under_all j : j<=C/2 -> (valueAt d0 r0 C j<=APz (dP d0))%Z.
Proof.
 intro J. destruct Empty as [Ev X]. rewrite (proj1 (lin3x10_root.half_even C Ev)) in X. destruct (lin3h70_root.bottom_readyL true ka K) as [V _].
 pose proof (Nat.Div0.mul_div_le C 2) as H.
 refine (Z.le_trans _ _ _ (lin3e573_order.mark_order d0 r0 C j C (C/2) (proj1 V) (proj1 (proj2 (proj2 V))) _ _ (le_n _) J) X);clear - J H;lia.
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
   + rewrite Nat.add_0_r,mark_s. pose proof (Nat.Div0.mul_div_le C 2) as Hh.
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
Theorem empty_guard (fr:lin3f27_link.front) lo hi : fr<>FV ->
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
