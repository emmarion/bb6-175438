(* lin3xs6_z_w43_guard: lin3w43_guard WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w43_guard. *)
From L3 Require lin3e20_zone lin3e223_place lin3e257_measured lin3e259_index lin3e41_tow lin3e504_hist lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e720_land lin3e725_tag lin3e9_unit lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3i09_trail lin3i42_link lin3xs6_z_i42_link lin3i49_form lin3xs6_z_i49_form lin3v10_fold lin3v13_link lin3xs6_z_v13_link lin3x05_guard lin3xs6_z_x05_guard.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e9_unit lin3e714_train lin3xs6_z_e714_train.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e659_bound lin3e716_iter lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e699_guard lin3e671_law lin3e720_land.
Import ListNotations.
From L3 Require Import lin3w43_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker lastTurn.
Local Transparent lin3e675_zero.fitsRow.
Local Open Scope nat_scope.
Theorem guard_any k (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 7<=k -> C mod 2=1 -> (lin3x05_guard.contact k<=AP (dP d))%Z -> (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z -> 2*(8*k+64)<=C ->
 0<wideMarker d r q -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r (S C) (S q)+3<=lin3e714_train.limit (dP d) ->
 S C<q /\ markerAt 2 (S C)<=S C/2+1 /\
 lin3xs6_z_v13_link.rowGuardV 9 d r (S C) (markerAt 2 (S C)) (S q) (slots k (S C)) (fr,3) lo hi /\
 (C mod 4=1 /\ lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))=(lin3f27_link.F1,3) \/
  C mod 4=3 /\ lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))=(lin3f27_link.FE,3)).
Proof.
 intros C d r q K Odd XA X4 Big Lq Nf Lo Hi.
 destruct (lin3x05_guard.occ_slots k K ltac:(fold C;lia) Odd X4) as [Bg Fr].
 destruct (lin3x05_guard.occ_layers k K Lq Odd XA) as (Cq & Sw). fold C d r q in Cq,Sw.
 split;[exact Cq|]. split;[exact (lin3v10_fold.marker_half (S C))|]. split;[|exact Fr].
 assert (Et:S q-S C=S (q-S C)) by lia.
 unfold lin3xs6_z_v13_link.rowGuardV. cbv zeta. rewrite Et.
 assert (Sv:lin3e716_iter.savedCount d r (S C) (markerAt 2 (S C)) (S (q-S C))=wideMarker d r q).
 { unfold lin3e716_iter.savedCount. replace (S C+(q-S C)) with q by lia. reflexivity. }
 rewrite Sv.
 split;[unfold lin3xs6_z_f10_guard.rOK;lia|]. split;[unfold lin3xs6_z_f10_guard.rOK;lia|].
 split;[exact (proj1 (lin3i09_trail.root_row_ok k C K Big))|].
 split;[intros _;exact (lin3i09_trail.root_row_ok k (S C) K ltac:(lia))|].
 split;[exact Sw|].
 split;[exact (lin3e725_tag.emitted_tags d r q (lin3i49_form.plain_root k K))|].
 split;[destruct (wideMarker d r q);[exact I|destruct fr;[exact I|exact I|congruence]]|].
 assert (Ag:lin3i42_link.gapsG (fr,3) (wideMarker d r q)=(fr,3)).
 { destruct (wideMarker d r q);[reflexivity|]. destruct fr;[reflexivity|reflexivity|congruence]. }
 split;[intros _;rewrite Ag;split;[reflexivity|exact Nf]|].
 split;[exact Bg|]. split;[exact Lo|exact Hi].
Qed.
