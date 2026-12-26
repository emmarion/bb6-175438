From L3 Require lin3e20_zone lin3e257_measured lin3e259_index lin3e41_tow lin3e504_hist lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_head lin3e669_origin lin3e671_law lin3e675_zero lin3e695_law lin3e696_room lin3e699_bound lin3e699_guard lin3e714_train lin3e716_iter lin3e718_law lin3e719_init lin3e720_land lin3e725_tag lin3f10_guard lin3f16_older lin3f18_sweep lin3f27_link lin3i09_trail lin3i42_link lin3i49_form lin3v13_link lin3v13_scan.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e714_train lin3e718_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e659_bound lin3e663_drift lin3e664_head lin3e675_zero lin3e716_iter lin3e257_measured lin3e259_index lin3e504_hist lin3e669_origin lin3e695_law lin3e719_init lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law lin3e663_rate lin3e720_land lin3f16_older.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker lastTurn.
From L3 Require Import lin3f18_sweep.
Local Transparent lin3e675_zero.fitsRow.
Theorem root_layersV k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 7<=k -> 0<wideMarker d r q -> rootFirst k C ->
 C<q /\ lin3v13_scan.guardsV d r C (markerAt 2 C) (S (q-C)).
Proof.
 intros C d r q K Lm First.
 assert (Case:seedCase k C (markerAt 2 C)) by (left;split;[exact First|split;reflexivity]).
 destruct (seed_keep k C (markerAt 2 C) K Case) as [Range Ready]. fold C d r in Range,Ready.
 pose proof (root_date k K) as F. fold C in F.
 pose proof (room_past k C K F) as Rm. pose proof (proj1 (turn_spec k K)) as Ts. fold q in Ts.
 pose proof (last_small k) as Ls. fold q in Ls.
 destruct (bottom_ready k K) as [V A].
 assert (Pos:forall a,a<=q-C -> 0<wideMarker d r (C+a)).
 { intros a Le. destruct (Ready a) as (_ & _ & Fo & _).
   pose proof (proj2 (drift d r (C+a) 0 (q-(C+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I.
   replace (C+a+(q-(C+a))) with q in I by lia. lia. }
 split;[lia|].
 intros a J. cbv zeta.
 split;[exact (Pos a ltac:(lia))|]. split;[exact (Ready a)|]. split.
 - destruct a as [|a];cbn [savedCount].
   + rewrite Nat.add_0_r. exact (initial_marks k K).
   + rewrite Nat.add_succ_r. exact (previous_valid k (C+a) K).
 - destruct a as [|a];cbn [savedCount].
   + right. split;[reflexivity|]. rewrite Nat.add_0_r.
     destruct (Ready 0) as (_ & Fit & _). cbn [savedCount] in Fit. rewrite Nat.add_0_r in Fit.
     unfold lin3e675_zero.fitsRow,pays in Fit. cbv zeta in Fit.
     destruct Fit as [X|[X Y]];[left;exact X|].
     destruct (Nat.lt_ge_cases (wideMarker d r C) (markerAt 2 C)) as [Lt|Ge];[left;exact Lt|right].
     split;[lia|exact Y].
   + left. left. destruct (Ready a) as (_ & _ & Fo & _).
     pose proof (proj2 (next_bar d r (C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
     change (retreat 0) with 17 in Dn. pose proof (Pos (S a) ltac:(lia)) as Z.
     rewrite (Nat.add_succ_r C a) in Z |- *. lia.
Qed.
Theorem root_guardV k (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 7<=k -> rootFirst k C -> 2*(8*k+64)<=C ->
 0<wideMarker d r q -> fr<>lin3f27_link.FV ->
 lin3i42_link.botOKG (dP d) (lin3f27_link.FE,3) (slots k C) ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r C (S q)+3<=lin3e714_train.limit (dP d) ->
 C<q /\
 lin3v13_link.rowGuardV 9 d r C (markerAt 2 C) (S q) (slots k C) (fr,3) lo hi.
Proof.
 intros C d r q K First Big Lq Nf Bg Lo Hi.
 destruct (root_layersV k K Lq First) as (Cq & Sw). fold C d r q in Cq,Sw.
 split;[exact Cq|].
 assert (Et:S q-C=S (q-C)) by lia.
 unfold lin3v13_link.rowGuardV. cbv zeta. rewrite Et.
 assert (Sv:lin3e716_iter.savedCount d r C (markerAt 2 C) (S (q-C))=wideMarker d r q).
 { unfold lin3e716_iter.savedCount. replace (C+(q-C)) with q by lia. reflexivity. }
 rewrite Sv.
 split;[unfold lin3f10_guard.rOK;lia|]. split;[unfold lin3f10_guard.rOK;lia|].
 split;[exact (proj1 (lin3i09_trail.root_row_ok k C K Big))|].
 split;[intros _;exact (lin3i09_trail.root_row_ok k C K Big)|].
 split;[exact Sw|].
 split;[exact (lin3e725_tag.emitted_tags d r q (lin3i49_form.plain_root k K))|].
 split;[destruct (wideMarker d r q);[exact I|destruct fr;[exact I|exact I|congruence]]|].
 assert (Ag:lin3i42_link.gapsG (fr,3) (wideMarker d r q)=(fr,3)).
 { destruct (wideMarker d r q);[reflexivity|]. destruct fr;[reflexivity|reflexivity|congruence]. }
 split;[intros _;rewrite Ag;split;[reflexivity|exact Nf]|].
 split;[exact Bg|]. split;[exact Lo|exact Hi].
Qed.
