(* lin3xt0_visit (stage lin3xt0): THE VISIT ALONE (register only; no level, no checker base): a row whose toll is paid at its half marker
   has the layer guards guardsV (lin3v13_scan) with the marker at u/2 at layer 0; positive saved count; prices fit at the deadline.  Split from lin3xt0_tall (17:09 rule). *)
From L3 Require lin3e20_zone lin3e223_place lin3e227_upper lin3e257_budget lin3e318_three lin3e38_lvl lin3e39_inst lin3e42_fast lin3e570_row lin3e573_order lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_prefix lin3e695_drop lin3e695_turn lin3e714_train lin3e716_iter lin3e725_tag lin3e735_plain lin3e735_train lin3e729_caller lin3e9_unit lin3f10_guard lin3f27_fold lin3f27_link lin3f56_lean lin3f59_rows lin3h97_row lin3h97_scan lin3i03_meter lin3i12_fee lin3i17_zone lin3i37_row lin3i42_link lin3i42_low lin3i43_cut lin3i43_lean lin3i43_root lin3v11_tierows lin3v13_link lin3v13_scan lin3w03_size lin3w12_guards lin3w12_rowg lin3w35_link lin3xb7_link lin3xe5_cut lin3e40_w4 lin3i48_level lin3i49_form lin3e565_seed.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e41_tow lin3e20_zone.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation APz := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation pricesFit := lin3e725_tag.pricesFit.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation gfront := lin3i42_link.gfront.
Local Notation rowD := lin3f27_fold.rowD.
Local Notation botG := lin3i42_link.botG.
Local Notation botOKG := lin3i42_link.botOKG.
Local Notation linkOK := lin3xb7_link.linkOK.
Local Notation liftP := lin3f27_fold.liftP.
Local Notation freeAt := lin3w12_guards.freeAt.
Local Opaque tollL wideMarker valueAt.
Section Tall.
Variables (d:ldat) (r:Z) (i u m:nat).
Hypothesis Pl : lin3e725_tag.plainRow d r.
Hypothesis Li : dlam d=lamT i.
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Lu : lin3e695_drop.linedUp d.
Hypothesis Mk : lin3e695_turn.markedFrom d r u.
Hypothesis Tl : (tollL (dP d)<=rowPrice d r u)%Z.
Hypothesis Pf : pricesFit d r u (u/2).
Hypothesis U2 : 2<=u.
Hypothesis UM : u<m.
Hypothesis Pos : (valueAt d r (m-1) 0<=APz (dP d))%Z.
Let V : lin3e664_prefix.viable d r := proj1 Pl.
(* pos_cut .. cut_last: the proofs of lin3xe5_cut (lin3i43_cut), which never use its hypothesis on a second marker *)
Lemma Pk v : u<=v -> v<m -> 0<wideMarker d r v.
Proof.
 intros A B. apply lin3i43_root.pos_wide;[lia|]. destruct Ra as (L & _).
 exact (Z.le_trans _ _ _ (lin3i43_cut.under_mono d r v (m-1) V ltac:(lia) ltac:(lia)) Pos).
Qed.
Lemma Kc t : lin3e716_iter.canKeep d r (u+t) (savedCount d r u (u/2) t).
Proof.
 destruct (lin3i37_row.turn_atoms d r u i V Ra Li Lu Mk Tl) as (F & Fo & Du & _).
 exact (lin3e716_iter.keep_later d r u (u/2) i V Li Ra Du ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia) F Fo Mk t).
Qed.
Lemma saved_tall : savedCount d r u (u/2) (m-u)=wideMarker d r (m-1).
Proof. replace (m-u) with (S (m-1-u)) by lia. rewrite lin3i43_root.saved_last. f_equal. lia. Qed.
Lemma positive_tall : 0<savedCount d r u (u/2) (m-u).
Proof. rewrite saved_tall. apply Pk;lia. Qed.
Lemma last_tall : pricesFit d r m (savedCount d r u (u/2) (m-u)).
Proof. rewrite saved_tall. pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as H. replace (S (m-1)) with m in H by lia. exact H. Qed.
(* first date: the marker is at most u/2, and if it is u/2 the toll is paid there *)
Lemma first_any : wideMarker d r u<u/2 \/ (wideMarker d r u=u/2 /\ (tollL (dP d)<=valueAt d r u (wideMarker d r u))%Z).
Proof.
 pose proof (proj1 (lin3e664_prefix.usable d r u V)) as Le. cbv zeta in Le.
 destruct (Nat.eq_dec (wideMarker d r u) (u/2)) as [E|N];[right|left;lia].
 split;[exact E|]. rewrite E. exact Tl.
Qed.
Theorem tall_layers : lin3v13_scan.guardsV d r u (u/2) (m-u).
Proof.
 intros a A. cbv zeta. split;[apply Pk;lia|]. split;[exact (Kc a)|]. destruct a as [|a].
 - cbn [lin3e716_iter.savedCount]. rewrite Nat.add_0_r. split;[exact Pf|]. right. split;[reflexivity|exact first_any].
 - pose proof V as (D & _ & C & _). pose proof (Kc a) as (_ & _ & Fa & _).
   destruct (lin3e663_drift.next_bar d r (u+a) i D C Li Fa) as [_ B].
   pose proof (lin3xe5_cut.retreat_two i) as R2. pose proof (Pk (u+S a) ltac:(lia) ltac:(lia)) as P. cbn [lin3e716_iter.savedCount].
   replace (u+S a) with (S (u+a)) in * by lia. split;[exact (lin3e725_tag.emitted_tags d r (u+a) Pl)|]. left. left. lia.
Qed.
End Tall.
