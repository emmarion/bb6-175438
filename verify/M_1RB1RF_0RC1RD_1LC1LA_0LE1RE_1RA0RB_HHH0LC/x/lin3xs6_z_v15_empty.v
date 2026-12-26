(* lin3xs6_z_v15_empty: lin3v15_empty WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v15_empty. *)
From L3 Require lin3b1_jump lin3b2_rle lin3d25_window lin3e105_skel lin3e20_zone lin3e223_place lin3e227_upper lin3e257_budget lin3e257_measured lin3e259_index lin3e288_reserve lin3e318_three lin3e38_lvl lin3e38_sz lin3e41_tow lin3e504_hist lin3e504_update lin3e525_tick lin3e546_gate lin3e570_row lin3e573_order lin3e653_start lin3e659_bound lin3e663_drift lin3e663_rate lin3e668_law lin3e669_origin lin3e670_initial lin3e671_law lin3e695_law lin3e696_last lin3e696_room lin3e699_bound lin3e699_guard lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_empty lin3e716_iter lin3e718_law lin3e720_land lin3e722_place lin3e724_origin lin3e725_tag lin3e729_slots lin3e786_switch lin3e787_seed lin3e787_visit lin3e93_sweep lin3e9_inv lin3e9_unit lin3f10_guard lin3xs6_z_f10_guard lin3f16_older lin3xs6_z_f16_older lin3f18_sweep lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f54_fee lin3h97_scan lin3i08_ten lin3i09_seed lin3i09_slots lin3i09_trail lin3i20_kinds lin3i42_link lin3xs6_z_i42_link lin3i48_shape lin3i49_form lin3xs6_z_i49_form lin3s6_kd lin3v13_link lin3xs6_z_v13_link lin3v13_scan lin3xs6_z_v13_scan lin3v15_mid.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e9_unit lin3e38_sz lin3e38_lvl lin3e105_skel lin3e714_train lin3xs6_z_e714_train lin3e546_gate lin3e504_update lin3e718_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e227_upper lin3e318_three lin3e525_tick lin3e570_row lin3e573_order lin3e659_bound lin3e663_drift lin3e9_inv lin3e716_iter lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e669_origin lin3e716_empty lin3e695_law lin3e696_last lin3e670_initial lin3e715_saved lin3e787_seed lin3e787_visit lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law lin3e663_rate lin3e720_land lin3e786_switch lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3f18_sweep.
From L3 Require Import lin3f18_sweep.
From L3 Require Import lin3v15_empty.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt wideMarker lastTurn.
Local Open Scope nat_scope.
Local Opaque rootDate wideMarker lastTurn.
Local Transparent lin3e675_zero.fitsRow.
Local Transparent valueAt.
Local Opaque valueAt.
Theorem empty_guardV k (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 7<=k -> rootEmpty k C -> 2*(8*k+64)<=C ->
 0<wideMarker d r q -> fr<>lin3f27_link.FV ->
 lin3i42_link.botOKG (dP d) (lin3f27_link.FE,3) (emptySlot k) ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r (S C) (S q)+3<=lin3e714_train.limit (dP d) ->
 S C<q /\ S (markerAt 2 C)<=S C/2+1 /\
 lin3xs6_z_v13_link.rowGuardV 9 d r (S C) (S (markerAt 2 C)) (S q) (emptySlot k) (fr,3) lo hi.
Proof.
 intros C d r q K E Big Lq Nf Bg Lo Hi.
 destruct (empty_layers k K Lq E) as (Cq & Sw). fold C d r q in Cq,Sw.
 split;[exact Cq|].
 split.
 { destruct E as [Ev _]. rewrite (mk_even C Ev).
   pose proof (Nat.div_mod C 2 ltac:(lia)). pose proof (Nat.div_mod (S C) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (S C) 2 ltac:(lia)). lia. }
 assert (Et:S q-S C=S (q-S C)) by lia.
 unfold lin3xs6_z_v13_link.rowGuardV. cbv zeta. rewrite Et.
 assert (Sv:lin3e716_iter.savedCount d r (S C) (S (markerAt 2 C)) (S (q-S C))=wideMarker d r q).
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
Theorem empty_guard k (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 7<=k -> rootEmpty k C -> 2*(8*k+64)<=C ->
 0<wideMarker d r q -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r (S C) (S q)+3<=lin3e714_train.limit (dP d) ->
 S C<q /\ S (markerAt 2 C)<=S C/2+1 /\
 lin3xs6_z_v13_link.rowGuardV 9 d r (S C) (S (markerAt 2 C)) (S q) (emptySlot k) (fr,3) lo hi /\
 (C mod 4=0 /\ lin3i42_link.botG (lin3f27_link.FE,3) (emptySlot k)=(lin3f27_link.FV,3) \/
  C mod 4=2 /\ lin3i42_link.botG (lin3f27_link.FE,3) (emptySlot k)=(lin3f27_link.F1,3)).
Proof.
 intros C d r q K E Big Lq Nf Lo Hi.
 destruct (empty_slots k K E ltac:(lia)) as [Bg Fr].
 destruct (empty_guardV k fr lo hi K E Big Lq Nf Bg Lo Hi) as (A & B & G).
 exact (conj A (conj B (conj G Fr))).
Qed.
