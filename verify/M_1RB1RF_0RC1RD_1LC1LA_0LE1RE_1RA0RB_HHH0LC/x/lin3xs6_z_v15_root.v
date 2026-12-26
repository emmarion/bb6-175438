(* lin3xs6_z_v15_root: lin3v15_root WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v15_root. *)
From L3 Require lin3e20_zone lin3e223_place lin3e257_measured lin3e259_index lin3e41_tow lin3e504_hist lin3e548_cut lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e714_train lin3xs6_z_e714_train lin3e720_land lin3e724_origin lin3f27_link lin3xs6_z_f27_link lin3i08_join lin3i09_slots lin3i20_kinds lin3i24_root lin3xs6_z_i24_root lin3i42_link lin3xs6_z_i42_link lin3v10_slot lin3v13_link lin3xs6_z_v13_link lin3v13_root lin3xs6_z_v13_root.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e659_bound lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e548_cut lin3e668_law lin3e695_law lin3e699_guard lin3e671_law lin3e720_land.
Import ListNotations.
From L3 Require Import lin3v15_root.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker lastTurn.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker lastTurn.
Theorem root_guard_any k (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 7<=k -> rootFirst k C -> 2*(8*k+64)<=C ->
 0<wideMarker d r q -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r C (S q)+3<=lin3e714_train.limit (dP d) ->
 C<q /\
 lin3xs6_z_v13_link.rowGuardV 9 d r C (markerAt 2 C) (S q) (slots k C) (fr,3) lo hi.
Proof.
 intros C d r q K First Big Lq Nf Lo Hi.
 pose proof (root_slots_any k C K (root_date k K) ltac:(lia)) as Bg.
 rewrite <-(lin3i08_join.root_scale k) in Bg.
 exact (lin3xs6_z_v13_root.root_guardV k fr lo hi K First Big Lq Nf Bg Lo Hi).
Qed.
