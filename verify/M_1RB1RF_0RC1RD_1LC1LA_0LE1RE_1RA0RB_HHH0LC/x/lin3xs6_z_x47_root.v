(* lin3xs6_z_x47_root: lin3x47_root WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x47_root. *)
From L3 Require lin3e653_start lin3e725_tag lin3f10_guard lin3xs6_z_f10_guard lin3f20_seed lin3xs6_z_f20_seed lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h97_scan lin3i08_join lin3i08_ten lin3i09_trail lin3i42_link lin3xs6_z_i42_link lin3i48_shape lin3i49_form lin3xs6_z_i49_form lin3v13_link lin3xs6_z_v13_link lin3v13_scan lin3xs6_z_v13_scan lin3v15_root lin3xs6_z_v15_root lin3x47_face lin3xs6_z_x47_face.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3e717_paid lin3e718_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e227_upper lin3e573_order lin3e659_bound lin3e663_drift lin3e716_iter lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e669_origin lin3e695_law lin3e696_last lin3e787_seed lin3e787_visit lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law lin3e663_rate lin3e720_land lin3e786_switch lin3f16_older lin3xs6_z_f16_older.
Import ListNotations.
From L3 Require Import lin3f18_sweep.
From L3 Require Import lin3f18_sweep.
From L3 Require Import lin3x47_root.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt wideMarker lastTurn.
Local Open Scope nat_scope.
Local Opaque rootDate wideMarker lastTurn.
Theorem full_guardV k (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 7<=k -> ~rootFirst k C -> rootFull k C -> 2*(8*k+64)<=C ->
 0<wideMarker d r q -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r (S C) (S q)+3<=lin3e714_train.limit (dP d) ->
 S C<q /\ markerAt 2 C<=S C/2+1 /\
 lin3xs6_z_v13_link.rowGuardV 9 d r (S C) (markerAt 2 C) (S q) (slots k C) (fr,3) lo hi.
Proof.
 intros C d r q K NF Fu Big Lq Nf Lo Hi.
 destruct (full_layers k K Lq NF Fu) as (Cq & Sw). fold C d r q in Cq,Sw.
 pose proof (root_date k K) as F. fold C in F.
 pose proof (lin3v15_root.root_slots_any k C K F ltac:(lia)) as Bg.
 split;[exact Cq|].
 split;[rewrite mk_succ;lia|].
 assert (Et:S q-S C=S (q-S C)) by lia.
 unfold lin3xs6_z_v13_link.rowGuardV. cbv zeta. rewrite Et.
 assert (Sv:lin3e716_iter.savedCount d r (S C) (markerAt 2 C) (S (q-S C))=wideMarker d r q).
 { unfold lin3e716_iter.savedCount. replace (S C+(q-S C)) with q by lia. reflexivity. }
 rewrite Sv.
 split;[unfold lin3xs6_z_f10_guard.rOK;lia|]. split;[unfold lin3xs6_z_f10_guard.rOK;lia|].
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
