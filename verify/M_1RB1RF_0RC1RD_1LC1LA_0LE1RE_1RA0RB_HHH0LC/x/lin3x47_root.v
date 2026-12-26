From L3 Require lin3e653_start lin3e725_tag lin3f10_guard lin3f20_seed lin3f27_fold lin3f27_link lin3h97_scan lin3i08_join lin3i08_ten lin3i09_trail lin3i42_link lin3i48_shape lin3i49_form lin3v13_link lin3v13_scan lin3v15_root lin3x47_face.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e714_train lin3e717_paid lin3e718_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e227_upper lin3e573_order lin3e659_bound lin3e663_drift lin3e716_iter lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e669_origin lin3e695_law lin3e696_last lin3e787_seed lin3e787_visit lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law lin3e663_rate lin3e720_land lin3e786_switch lin3f16_older.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt wideMarker lastTurn.
From L3 Require Import lin3f18_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate wideMarker lastTurn.
From L3 Require Import lin3f18_sweep.
Definition fullPay k : N :=
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 Z.to_N (valueAt d r C (markerAt 2 C)-tollL (dP d)).
Theorem full_rear k (U:list run) ws (T:list run) :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 ~rootFirst k C -> rootFull k C ->
 lin3e786_switch.secondToll k=true -> lin3e653_start.horizonX k<=lin3e668_law.finalCall C ->
 U=lin3f27_fold.rowsRuns ws T ->
 lin3e787_visit.lastRear k U=
 lin3e716_iter.rearAfter d r (S C) (markerAt 2 C) (S (lastTurn k-S C))
  (lin3x47_face.paidBase (dP d) (fullPay k) (slots k C) (lin3f27_fold.rowsRuns (lin3i48_shape.secondRow k::ws) T)).
Proof.
 intros C d r NF Fu Toll L ->.
 unfold lin3e787_visit.lastRear,lin3e787_seed.seedAt. cbv zeta. fold C d r.
 destruct (lin3e787_seed.first_dec k C) as [X|_];[contradiction|].
 destruct (lin3e787_seed.full_dec k C) as [_|X];[|contradiction].
 rewrite lin3i08_join.bottom_slots. fold C.
 rewrite (lin3i08_ten.second_row k C _ Toll L).
 reflexivity.
Qed.
Theorem full_ends k y :
 let d:=lowD k 3 in
 7<=k -> ~rootFirst k (rootDate k) -> rootFull k (rootDate k) -> y<=lin3e714_train.limit (dP d) ->
 lin3e717_paid.endBounds (dP d) y (fullPay k).
Proof.
 intros d K NF Fu Y. exact (lin3f20_seed.full_end k y K NF Fu Y).
Qed.
Theorem full_layers k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 7<=k -> 0<wideMarker d r q -> ~rootFirst k C -> rootFull k C ->
 S C<q /\ lin3h97_scan.guardsW d r (S C) (markerAt 2 C) (S (q-S C)).
Proof.
 intros C d r q K Lm NF Fu.
 assert (Gap:seedGap k) by (intro X;contradiction).
 assert (Case:seedCase k (S C) (markerAt 2 C)) by (right;left;split;[exact NF|split;[exact Fu|split;reflexivity]]).
 destruct (seed_keep k _ _ K Case) as [Range Ready]. fold C d r in Range,Ready.
 pose proof (root_date k K) as F. fold C in F.
 pose proof (room_past k C K F) as Rm. pose proof (proj1 (turn_spec k K)) as Ts. fold q in Ts.
 pose proof (last_small k) as Ls. fold q in Ls.
 destruct (bottom_ready k K) as [V A].
 assert (Pos:forall a,a<=q-S C -> 0<wideMarker d r (S C+a)).
 { intros a Le. destruct (Ready a) as (_ & _ & Fo & _).
   pose proof (proj2 (drift d r (S C+a) 0 (q-(S C+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I.
   replace (S C+a+(q-(S C+a))) with q in I by lia. lia. }
 split;[lia|].
 intros a J. cbv zeta.
 split;[exact (Pos a ltac:(lia))|]. split;[exact (Ready a)|]. split.
 - destruct a as [|a];cbn [savedCount].
   + rewrite Nat.add_0_r. pose proof (Pos 0 ltac:(lia)) as P0. rewrite Nat.add_0_r in P0.
     exact (proj2 (first_row k _ _ K Case Gap P0)).
   + rewrite Nat.add_succ_r. exact (previous_valid k (S C+a) K).
 - left. destruct a as [|a];cbn [savedCount].
   + rewrite Nat.add_0_r. pose proof (Pos 0 ltac:(lia)) as P0. rewrite Nat.add_0_r in P0.
     exact (proj1 (first_row k _ _ K Case Gap P0)).
   + destruct (Ready a) as (_ & _ & Fo & _).
     pose proof (proj2 (next_bar d r (S C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
     change (retreat 0) with 17 in Dn. pose proof (Pos (S a) ltac:(lia)) as Z.
     rewrite (Nat.add_succ_r (S C) a) in Z |- *. lia.
Qed.
Lemma mk_succ C : markerAt 2 C=S C/2.
Proof. unfold markerAt. replace (C+1) with (S C) by lia. reflexivity. Qed.
Theorem full_guardV k (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 7<=k -> ~rootFirst k C -> rootFull k C -> 2*(8*k+64)<=C ->
 0<wideMarker d r q -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r (S C) (S q)+3<=lin3e714_train.limit (dP d) ->
 S C<q /\ markerAt 2 C<=S C/2+1 /\
 lin3v13_link.rowGuardV 9 d r (S C) (markerAt 2 C) (S q) (slots k C) (fr,3) lo hi.
Proof.
 intros C d r q K NF Fu Big Lq Nf Lo Hi.
 destruct (full_layers k K Lq NF Fu) as (Cq & Sw). fold C d r q in Cq,Sw.
 pose proof (root_date k K) as F. fold C in F.
 pose proof (lin3v15_root.root_slots_any k C K F ltac:(lia)) as Bg.
 split;[exact Cq|].
 split;[rewrite mk_succ;lia|].
 assert (Et:S q-S C=S (q-S C)) by lia.
 unfold lin3v13_link.rowGuardV. cbv zeta. rewrite Et.
 assert (Sv:lin3e716_iter.savedCount d r (S C) (markerAt 2 C) (S (q-S C))=wideMarker d r q).
 { unfold lin3e716_iter.savedCount. replace (S C+(q-S C)) with q by lia. reflexivity. }
 rewrite Sv.
 split;[unfold lin3f10_guard.rOK;lia|]. split;[unfold lin3f10_guard.rOK;lia|].
 split;[exact (proj1 (lin3i09_trail.root_row_ok k C K Big))|].
 split;[intros _;exact (lin3i09_trail.root_row_ok k (S C) K ltac:(lia))|].
 split;[exact (lin3v13_scan.guards_V _ _ _ _ _ Sw)|].
 split;[exact (lin3e725_tag.emitted_tags d r q (lin3i49_form.plain_root k K))|].
 split;[destruct (wideMarker d r q);[exact I|destruct fr;[exact I|exact I|congruence]]|].
 assert (Ag:lin3i42_link.gapsG (fr,3) (wideMarker d r q)=(fr,3)).
 { destruct (wideMarker d r q);[reflexivity|]. destruct fr;[reflexivity|reflexivity|congruence]. }
 split;[intros _;rewrite Ag;split;[reflexivity|exact Nf]|].
 split;[exact Bg|]. split;[exact Lo|exact Hi].
Qed.
