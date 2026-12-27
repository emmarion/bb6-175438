From L3 Require Import b2_to_e25_far2 e110_to_h08_path e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e232_to_e493_land
 e259_to_i38_budget e318_to_e675_turn e343_to_e695_law e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e499_to_e512_hit e648_to_x93_return
 e650_to_xv4_visit e674_to_i47_put e714_to_x04_gap e715_to_v19_ctwo e725_space_to_space e734_to_x03_tape e774_to_xf2_cut e786_to_v10_fold
 f17_to_h93_rows i03_to_zf0_contact i04_to_x47_face i12_to_w12_guards.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require lin3e718_law.
Import lin3e714_train lin3e717_paid lin3e718_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e41_tow.
Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e227_upper lin3e573_order lin3e659_bound lin3e663_drift lin3e716_iter lin3e257_measured lin3e259_index
 lin3e504_hist lin3e668_law lin3e669_origin lin3e695_law lin3e696_last lin3e787_seed lin3e787_visit lin3e699_guard lin3e699_bound lin3e696_room
 lin3e671_law lin3e663_rate lin3e720_land lin3e786_switch lin3f16_older lin3f18_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque valueAt rootDate wideMarker lastTurn.
Definition fullPay k : N :=
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 Z.to_N (valueAt d r C (markerAt 2 C)-tollL (dP d)).
Theorem full_ends k y :
 let d:=lowD k 3 in
 6<=k -> ~rootFirst k (rootDate k) -> rootFull k (rootDate k) -> y<=lin3e714_train.limit (dP d) ->
 lin3e717_paid.endBounds (dP d) y (fullPay k).
Proof.
 intros d K NF Fu Y. exact (lin3f20_seed.full_end k y K NF Fu Y).
Qed.
Theorem full_layers k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 6<=k -> 0<wideMarker d r q -> ~rootFirst k C -> rootFull k C ->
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
 6<=k -> ~rootFirst k C -> rootFull k C -> 2*(8*k+64)<=C ->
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
