(* lin3xs6_z_x01_empty: lin3x01_empty WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x01_empty. *)
From L3 Require lin3e20_zone lin3e257_measured lin3e259_index lin3e41_tow lin3e504_hist lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_prefix lin3e664_solid lin3e669_origin lin3e670_initial lin3e671_law lin3e675_zero lin3e696_room lin3e699_bound lin3e699_guard lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e716_turn lin3e725_tag lin3f10_guard lin3xs6_z_f10_guard lin3f16_older lin3xs6_z_f16_older lin3f18_sweep lin3f27_link lin3xs6_z_f27_link lin3h97_scan lin3i09_trail lin3i42_link lin3xs6_z_i42_link lin3i49_form lin3xs6_z_i49_form lin3v13_link lin3xs6_z_v13_link lin3v13_scan lin3xs6_z_v13_scan lin3v15_empty lin3xs6_z_v15_empty.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e659_bound lin3e663_drift lin3e664_solid lin3e664_prefix lin3e675_zero lin3e716_turn lin3e716_iter lin3e257_measured lin3e259_index lin3e504_hist lin3e669_origin lin3e670_initial lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law lin3e663_rate lin3f16_older lin3xs6_z_f16_older.
Import ListNotations.
From L3 Require Import lin3f18_sweep.
From L3 Require Import lin3f18_sweep.
From L3 Require Import lin3x01_empty.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker lastTurn.
Local Open Scope nat_scope.
Local Opaque rootDate wideMarker lastTurn.
Local Transparent lin3e675_zero.fitsRow.
Local Notation mk2 := (markerAt 2).
Theorem empty_guard2 k (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 let sv:=lin3v15_empty.emptySlot k in
 7<=k -> rootEmpty k C -> 2*(8*k+64)<=C ->
 0<wideMarker d r (S q) -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r (S C) (S (S q))+3<=lin3e714_train.limit (dP d) ->
 S C<q /\ S (mk2 C)<=S C/2+1 /\
 lin3xs6_z_v13_link.rowGuardV 9 d r (S C) (S (mk2 C)) (S (S q)) sv (fr,3) lo hi /\
 (C mod 4=0 /\ lin3i42_link.botG (lin3f27_link.FE,3) sv=(lin3f27_link.FV,3) \/
  C mod 4=2 /\ lin3i42_link.botG (lin3f27_link.FE,3) sv=(lin3f27_link.F1,3)).
Proof.
 intros C d r q sv K E Big Pos Nf Lo Hi.
 destruct (lin3v15_empty.empty_slots k K E ltac:(fold C;lia)) as [Bg Fr].
 destruct (empty_plus k K E Pos) as (Cq & Lq & _ & Sw). fold C d r q in Cq,Lq,Sw.
 split;[exact Cq|].
 split.
 { destruct E as [Ev _]. rewrite (lin3v15_empty.mk_even C Ev).
   pose proof (Nat.div_mod C 2 ltac:(lia)). pose proof (Nat.div_mod (S C) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (S C) 2 ltac:(lia)). lia. }
 split;[|exact Fr].
 assert (Et:S (S q)-S C=S (S q-S C)) by lia.
 unfold lin3xs6_z_v13_link.rowGuardV. cbv zeta. rewrite Et in *.
 assert (Sv:lin3e716_iter.savedCount d r (S C) (S (mk2 C)) (S (S q-S C))=wideMarker d r (S q)).
 { unfold lin3e716_iter.savedCount. replace (S C+(S q-S C)) with (S q) by lia. reflexivity. }
 rewrite Sv.
 split;[unfold lin3xs6_z_f10_guard.rOK;lia|]. split;[unfold lin3xs6_z_f10_guard.rOK;lia|].
 split;[exact (proj1 (lin3i09_trail.root_row_ok k C K Big))|].
 split;[intros _;exact (lin3i09_trail.root_row_ok k (S C) K ltac:(lia))|].
 split;[exact (lin3v13_scan.guards_V _ _ _ _ _ Sw)|].
 split;[exact (lin3e725_tag.emitted_tags d r (S q) (lin3i49_form.plain_root k K))|].
 split;[destruct (wideMarker d r (S q));[exact I|destruct fr;[exact I|exact I|congruence]]|].
 assert (Ag:lin3i42_link.gapsG (fr,3) (wideMarker d r (S q))=(fr,3)).
 { destruct (wideMarker d r (S q));[reflexivity|]. destruct fr;[reflexivity|reflexivity|congruence]. }
 split;[intros _;rewrite Ag;split;[reflexivity|exact Nf]|].
 split;[exact Bg|]. split;[exact Lo|exact Hi].
Qed.
