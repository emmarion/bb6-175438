From L3 Require Import e105_to_e707_train e110_to_h08_path e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e227_to_e335_child e232_to_e493_land
 e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e259_to_i38_budget e318_to_e675_turn e39_to_w08_pow e445_to_i49_final e448_to_f23_slots
 e491_to_e706_join e499_to_e512_hit e648_to_x93_return e674_to_i47_put e679_to_e695_base e697_to_h22_four e714_to_x04_gap e725_space_to_space
 e734_to_x03_tape e736_to_x05_slot ex6u_to_xt1_lscan f17_to_h93_rows i03_to_zf0_contact i42_to_xy3_slot.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e9_unit lin3e221_loop lin3e41_tow.
Import lin3e9_unit lin3f10_guard lin3e221_loop lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e288_reserve lin3e42_fast
 lin3e525_tick lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Transparent lin3e675_zero.fitsRow.
Local Notation hold := lin3e288_reserve.hold.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation APz := lin3e9_unit.AP.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Section Line.
Variables (n m L:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation C := (4*m+12).
Hypothesis K : 7<=ka.
Hypothesis Ready : lin3x08_ready.rootReady n (S C).
Hypothesis Lim : forall Q, Q<=C -> RLt ka Q.
Hypothesis Late : S C<=L.
Hypothesis Zero : (valueAt d0 r0 L 0<=APz (dP d0))%Z.
Lemma pl0 : lin3e725_tag.plainRow d0 r0. Proof.
 split;[exact (proj1 (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K)))|]. split.
 - rewrite (lin3h95_root.root_size ka 3). apply Nat.mod_divide;[clear;lia|]. exists (PK ka+2). unfold Pnx. clear. lia.
 - intro x. rewrite (lin3h95_root.root_lam ka 3),(lin3h95_root.root_kap ka 3). exact (lin3e735_plain.tier_residue ka 0 (PeanoNat.Nat.lt_le_incl _ _ K) x).
Qed.
Lemma mark_c : markerAt 2 C=2*m+6.
Proof. unfold lin3e259_index.markerAt. rewrite <-(Nat.div_unique (C+1) 2 (2*m+6) 1) by (clear;lia). clear. lia. Qed.
Lemma mark_s : markerAt 2 (S C)=2*m+7.
Proof. unfold lin3e259_index.markerAt. replace (S C+1) with ((2*m+7)*2) by (clear;lia). rewrite Nat.div_mul by (clear;lia). clear. lia. Qed.
Lemma pos_all a : a<=L-S C -> 0<wideMarker d0 r0 (S C+a).
Proof.
 intro Le. destruct Ready as (_ & Keep & _). destruct (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A].
 assert (Pq:0<wideMarker d0 r0 L) by (apply lin3i43_root.pos_wide;[clear - Late;lia|exact Zero]).
 destruct (Keep a) as (_ & _ & Fo & _).
 pose proof (proj2 (lin3e663_drift.drift d0 r0 (S C+a) 0 (L-(S C+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I0.
 replace (S C+a+(L-(S C+a))) with L in I0 by (clear - Le Late;lia). clear - I0 Pq. lia.
Qed.
Theorem root_layers : lin3v13_scan.guardsV d0 r0 (S C) (markerAt 2 (S C)) (S (L-S C)).
Proof.
 destruct Ready as (_ & Keep & _). destruct (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A].
 intros a J. cbv zeta.
 split;[exact (pos_all a ltac:(clear - J;lia))|]. split;[exact (Keep a)|]. split.
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + rewrite Nat.add_0_r,mark_s. apply lin3e725_tag.tags_before;[exact pl0|clear;lia|].
     intros j Hj. exact (lin3h98_mass.limit_under true ka C j K (Lim C (le_n _)) ltac:(rewrite mark_c;clear - Hj;lia)).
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
Lemma one_adv Q (d:nat) (G:N) :
 @advance true ka Q (startRow d G)=
 (S d,lin3e525_tick.sixGap (upperP ka),Some (hold (upperP ka) G (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due true ka Q) d)),None).
Proof. reflexivity. Qed.
Theorem root_slot : lin3i42_link.botOKG (dP d0) (FE,3) (lin3x03_mid.cutRow n m 1) /\ lin3x07_lend.frontV (lin3x03_mid.cutRow n m 1)=(FV,3).
Proof.
 assert (E:lin3x03_mid.cutRow n m 1=@advance true ka (2*((2*m+4)+2)) (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true ka (2*m+4)))) by reflexivity.
 rewrite one_adv in E. rewrite E. clear E.
 assert (H:forall Q,Q<=2*(2*m+4)+4 -> RLt ka Q) by (intros Q HQ;apply Lim;clear - HQ;lia).
 assert (R:lin3e42_fast.RegA (upperP ka)) by exact (lin3e42_fast.regA_PL ka 1 ltac:(clear - K;lia)).
 assert (D:upperP ka mod 4=0) by (replace (upperP ka) with ((PK ka+2)*4) by (unfold upperP,Pnx;clear;lia);apply Nat.Div0.mod_mul).
 assert (Ea:forall v j,2<=v -> v<=2*(2*m+4)+4 -> j=markerAt 2 v ->
   lin3e722_price.earlyPrice (upperP ka) (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due true ka v) j)).
 { intros v j L1 U ->. exact (lin3h99_price.early_gen ka v K L1 (H v U)). }
 destruct (lin3h99_price.tops (2*m+4)) as (T1 & T2 & T3 & T4 & T5).
 pose proof (lin3h99_price.refund_gen ka (2*m+4) R D (Ea (2*(2*m+4)+1) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T1)
   (Ea (2*(2*m+4)+2) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T2) (Ea (2*(2*m+4)+3) (S (S (2*m+4))) ltac:(clear;lia) ltac:(clear;lia) T3)) as Zr.
 pose proof (Ea (2*((2*m+4)+2)) ((2*m+4)+2) ltac:(clear;lia) ltac:(clear;lia) T4) as (X0 & X1 & _).
 pose proof (lin3i20_kinds.rich_tagged _ _ Zr) as T. rewrite N2Z.id in T.
 change (dP d0) with (upperP ka).
 destruct (lin3f54_fee.hold_fee (upperP ka) _ _ (proj1 R) T X0 X1) as [(Fl & Fu & Fr) Bg].
 pose proof (lin3f27_link.p4_nonneg (upperP ka)) as N0.
 split.
 - split;[reflexivity|]. split;[discriminate|]. split;[reflexivity|].
   unfold lin3i42_link.feeRange. split;[clear - Bg N0;lia|exact Fu].
 - unfold lin3x07_lend.frontV. cbn [lin3i42_link.botG fst snd]. rewrite Fr. reflexivity.
Qed.
End Line.
