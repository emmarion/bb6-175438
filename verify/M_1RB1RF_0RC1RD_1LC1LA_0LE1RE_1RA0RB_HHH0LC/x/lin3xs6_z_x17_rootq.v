(* lin3xs6_z_x17_rootq: lin3x17_rootq WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x17_rootq. *)
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_gate lin3e257_measured lin3e259_index lin3e271_full lin3e288_reserve lin3e35_kap lin3e41_tow lin3e42_fast lin3e512_turn lin3e525_tick lin3e573_order lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_head lin3e675_zero lin3e695_base lin3e707_token lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e722_place lin3e722_price lin3e724_save lin3e725_tag lin3e735_plain lin3e9_unit lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3h15_e504_hist lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate lin3h70_root lin3h95_root lin3h95_scale lin3h97_row lin3h98_mass lin3h99_nine lin3h99_price lin3i42_link lin3xs6_z_i42_link lin3i43_root lin3v13_link lin3xs6_z_v13_link lin3v13_scan lin3xs6_z_v13_scan lin3x03_mid lin3x07_lend lin3xs6_z_x07_lend lin3x08_ready lin3xs6_z_x08_ready.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3f10_guard lin3xs6_z_f10_guard lin3e221_loop lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e42_fast lin3e525_tick lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate.
From L3 Require Import lin3x17_rootq.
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
Local Open Scope nat_scope.
Local Transparent lin3e675_zero.fitsRow.
Section Line.
Variables (n m L:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation C := (4*m+14).
Hypothesis K : 7<=ka.
Hypothesis Ready : lin3x08_ready.rootReady n (S C).
Hypothesis Lim : forall Q, Q<=C -> RLt ka Q.
Hypothesis Late : S C<=L.
Hypothesis Zero : (valueAt d0 r0 L 0<=APz (dP d0))%Z.
Hypothesis Big : 2*(8*ka+64)<=C.
Lemma pl0 : lin3e725_tag.plainRow d0 r0. Proof.
 split;[exact (proj1 (lin3h70_root.bottom_readyL true ka K))|]. split.
 - rewrite (lin3h95_root.root_size ka 3). apply Nat.mod_divide;[clear;lia|]. exists (PK ka+2). unfold Pnx. clear. lia.
 - intro x. rewrite (lin3h95_root.root_lam ka 3),(lin3h95_root.root_kap ka 3). exact (lin3e735_plain.tier_residue ka 0 K x).
Qed.
Lemma mark_c : markerAt 2 C=2*m+7.
Proof. unfold lin3e259_index.markerAt. rewrite <-(Nat.div_unique (C+1) 2 (2*m+7) 1) by (clear;lia). clear. lia. Qed.
Lemma mark_s : markerAt 2 (S C)=2*m+8.
Proof. unfold lin3e259_index.markerAt. replace (S C+1) with ((2*m+8)*2) by (clear;lia). rewrite Nat.div_mul by (clear;lia). clear. lia. Qed.
Lemma pos_all a : a<=L-S C -> 0<wideMarker d0 r0 (S C+a).
Proof.
 intro Le. destruct Ready as (_ & Keep & _). destruct (lin3h70_root.bottom_readyL true ka K) as [V A].
 assert (Pq:0<wideMarker d0 r0 L) by (apply lin3i43_root.pos_wide;[clear - Late;lia|exact Zero]).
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
Lemma three_adv Q1 Q2 Q3 (d:nat) (G:N) :
 @advance true ka Q3 (@advance true ka Q2 (@advance true ka Q1 (startRow d G)))=
 (S (S d),lin3e525_tick.sixGap (upperP ka),
  Some (lin3e271_full.train_cost (upperP ka) (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due true ka Q2) (S d)) (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due true ka Q3) (S d))),
  Some (lin3e288_reserve.save (upperP ka) G (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due true ka Q1) d) (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due true ka Q2) (S d)))).
Proof. rewrite lin3h99_nine.two_adv. reflexivity. Qed.
Theorem root_slot : lin3i42_link.botOKG (dP d0) (FE,3) (lin3x03_mid.cutRow n m 3) /\ lin3xs6_z_x07_lend.frontV (lin3x03_mid.cutRow n m 3)=(F1,3).
Proof.
 assert (E:lin3x03_mid.cutRow n m 3=@advance true ka (S (S (2*((2*m+4)+2)))) (@advance true ka (S (2*((2*m+4)+2))) (@advance true ka (2*((2*m+4)+2))
   (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true ka (2*m+4)))))) by reflexivity.
 rewrite three_adv in E. rewrite E. clear E.
 assert (H:forall Q,Q<=2*(2*m+4)+6 -> RLt ka Q) by (intros Q HQ;apply Lim;clear - HQ;lia).
 split;[|reflexivity].
 assert (R:lin3e42_fast.RegA (upperP ka)) by exact (lin3e42_fast.regA_PL ka 1 ltac:(clear - K;lia)).
 assert (D:upperP ka mod 4=0) by (replace (upperP ka) with ((PK ka+2)*4) by (unfold upperP,Pnx;clear;lia);apply Nat.Div0.mod_mul).
 assert (Ea:forall v j,2<=v -> v<=2*(2*m+4)+6 -> j=markerAt 2 v ->
   lin3e722_price.earlyPrice (upperP ka) (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due true ka v) j)).
 { intros v j L1 U ->. exact (lin3h99_price.early_gen ka v K L1 (H v U)). }
 destruct (lin3h99_price.tops (2*m+4)) as (T1 & T2 & T3 & T4 & T5).
 destruct (lin3h99_price.tops ((2*m+4)+2)) as (_ & T6 & _).
 pose proof (lin3h99_price.refund_gen ka (2*m+4) R D (Ea (2*(2*m+4)+1) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T1)
   (Ea (2*(2*m+4)+2) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T2) (Ea (2*(2*m+4)+3) (S (S (2*m+4))) ltac:(clear;lia) ltac:(clear;lia) T3)) as Zr.
 pose proof (Ea (2*((2*m+4)+2)) ((2*m+4)+2) ltac:(clear;lia) ltac:(clear;lia) T4) as Pa.
 pose proof (Ea (S (2*((2*m+4)+2))) (S ((2*m+4)+2)) ltac:(clear;lia) ltac:(clear;lia) ltac:(rewrite T5;f_equal;clear;lia)) as Pb.
 pose proof (Ea (S (S (2*((2*m+4)+2)))) (S ((2*m+4)+2)) ltac:(clear;lia) ltac:(clear;lia) ltac:(rewrite T6;f_equal;clear;lia)) as Pc.
 pose proof (lin3e724_save.saved_price (upperP ka) _ _ _ R D Pa Pb Zr) as S0. cbv zeta in S0. rewrite N2Z.id in S0.
 split;[reflexivity|]. split;[reflexivity|]. change (dP d0) with (upperP ka).
 split;[exact (lin3e722_place.good_fee (upperP ka) _ _ R D Pb Pc)|].
 split;[exact (proj1 S0)|]. split;[exact (proj1 (proj2 R))|exact (proj2 S0)].
Qed.
Theorem root_guard (fr:lin3f27_link.front) lo hi : fr<>FV ->
 Pnx (dP d0)+39<=lo -> hi+lin3f27_link.rowGrow d0 r0 (S C) (S L)+3<=lin3e714_train.limit (dP d0) ->
 lin3xs6_z_v13_link.rowGuardV 9 d0 r0 (S C) (markerAt 2 (S C)) (S L) (lin3x03_mid.cutRow n m 3) (fr,3) lo hi /\
 0<savedCount d0 r0 (S C) (markerAt 2 (S C)) (S L-S C).
Proof.
 intros Nf Lo Hi. pose proof root_layers as Sw.
 assert (Et:S L-S C=S (L-S C)) by (clear - Late;lia).
 assert (Sv:savedCount d0 r0 (S C) (markerAt 2 (S C)) (S (L-S C))=wideMarker d0 r0 L).
 { rewrite lin3i43_root.saved_last. f_equal. clear - Late. lia. }
 assert (Pq:0<wideMarker d0 r0 L) by (apply lin3i43_root.pos_wide;[clear - Late;lia|exact Zero]).
 assert (Ok:lin3h97_row.rowOK d0 r0 (S C)).
 { destruct (lin3h95_scale.root_lean d0 r0 ka (S C) K (lin3h95_root.root_sizeL ka 3) (lin3h95_root.root_lam ka 3)
     (lin3h95_root.root_kap ka 3) pl0 (proj2 (lin3h70_root.bottom_readyL true ka K)) ltac:(clear - Big;lia)) as (_ & HA & HB & HC).
   split;[|exact (conj (lin3e695_base.root_lined ka K) (conj HA (conj HB HC)))].
   rewrite (lin3h95_root.root_size ka 3). unfold Pnx.
   pose proof (proj1 (lin3e707_token.large_scale ka ltac:(clear - K;lia))) as B. unfold PK. clear - B. lia. }
 split;[|rewrite Et,Sv;exact Pq].
 unfold lin3xs6_z_v13_link.rowGuardV. cbv zeta. rewrite Et,Sv.
 split;[unfold lin3xs6_z_f10_guard.rOK;clear;lia|]. split;[unfold lin3xs6_z_f10_guard.rOK;clear;lia|].
 split;[exact (proj1 Ok)|]. split;[intros _;exact Ok|]. split;[exact Sw|].
 split;[exact (lin3e725_tag.emitted_tags d0 r0 L pl0)|].
 split;[destruct (wideMarker d0 r0 L);[exact I|destruct fr;[exact I|exact I|congruence]]|].
 assert (Ag:lin3i42_link.gapsG (fr,3) (wideMarker d0 r0 L)=(fr,3)).
 { destruct (wideMarker d0 r0 L);[reflexivity|]. destruct fr;[reflexivity|reflexivity|congruence]. }
 split;[intros _;rewrite Ag;split;[reflexivity|exact Nf]|].
 split;[exact (proj1 root_slot)|]. split;[exact Lo|exact Hi].
Qed.
End Line.
