(* lin3xs6_z_v22_second: lin3v22_second WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v22_second. *)
From L3 Require lin3e20_zone lin3e223_place lin3e38_lvl lin3e40_w4 lin3e41_tow lin3e42_fast lin3e437_six lin3e554_source lin3e565_seed lin3e565_tail lin3e566_core lin3e653_start lin3e668_law lin3e695_line lin3e714_train lin3xs6_z_e714_train lin3e725_tag lin3e726_lean lin3e726_paid lin3e727_after lin3e729_caller lin3e734_room lin3f10_guard lin3xs6_z_f10_guard lin3f26_base lin3f26_older lin3f56_shape lin3xs6_z_f56_shape lin3i24_guard lin3xs6_z_i24_guard lin3i24_top lin3xs6_z_i24_top.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e38_lvl lin3e41_tow lin3e223_place lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e668_law lin3e42_fast lin3f10_guard lin3xs6_z_f10_guard.
From L3 Require Import lin3e437_six lin3e554_source lin3e42_fast lin3e653_start lin3e565_tail lin3e566_core lin3e565_seed lin3e714_train lin3xs6_z_e714_train lin3e725_tag lin3e734_room.
From L3 Require Import lin3f26_base.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e714_train lin3xs6_z_e714_train.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e725_tag lin3e668_law.
From L3 Require Import lin3e727_after lin3f26_older lin3f26_base lin3e729_caller.
From L3 Require Import lin3e695_line lin3e726_lean lin3e726_paid lin3e727_after lin3e734_room lin3f26_older lin3f26_base.
From L3 Require Import lin3e565_tail lin3e566_core lin3i24_top lin3xs6_z_i24_top.
From L3 Require Import lin3v22_second.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper.
Theorem second_body_guard3 k C lo hi :
 let P2:=Pnx (upperP k) in let d:=secondD k in let r2:=initialUpper k in
 let m:=finalCall C in let x:=horizonX k in let T:=S (m-x) in
 7<=k -> twoGuards k C -> x mod 4=3 ->
 64<=lo -> Pnx P2+36<=lo+T*(P2+3) -> hi+T*(P2+3)+x/2+3*P2+14<=limit P2 ->
 bodyGuard2 21 d r2 x T (returnFields d r2 x) lo hi.
Proof.
 intros P2 d r2 m x T K Gd D Lo Mid Hi.
 pose proof (plain_second k K) as Pl. fold d r2 in Pl.
 pose proof (lin3e734_room.old_enough k K) as Old. fold x in Old.
 assert (Rg:RegA (dP d)) by exact (regA_PL k 2 ltac:(lia)).
 assert (Y:x=S (S (thirdDate (thirdLength x)))).
 { pose proof (third_tail x ltac:(lia)) as T0. pose proof (Nat.div_mod x 4 ltac:(lia)).
   unfold thirdDate in *. lia. }
 unfold bodyGuard2. cbv zeta. change (dP d) with P2 in *.
 split;[unfold rOK;lia|]. split;[unfold rOK;lia|].
 split. { pose proof (proj1 (regPL k 2 ltac:(lia))) as F. change (976<=P2) in F. lia. }
 split;[exact (second_lined k K)|].
 split. { intros v y h0 P0 x0 V. exact (second_paid_end k v y K V). }
 split. { intros v y p h0 P0 x0 V. exact (second_lean_middle k v y p K V). }
 split. { intros v y h0 P0 x0 D0 g V. exact (second_lean_end k v y K V). }
 split;[exact Gd|]. split;[exact (second_saved_le k x (x/2) T Gd)|].
 split;[|lia].
 refine (lin3f56_shape.bot_word d r2 x Rg (proj1 (proj2 Pl)) (lin3e40_w4.lamT_ge 1) Y _).
 intros i I. apply (second_early k i K);[unfold localDate in I;lia|].
 fold x. clear -I. lia.
Qed.
Theorem second_body_guard1 k C lo hi :
 let P2:=Pnx (upperP k) in let d:=secondD k in let r2:=initialUpper k in
 let m:=finalCall C in let x:=horizonX k in let T:=S (m-x) in
 7<=k -> twoGuards k C -> x mod 4=1 ->
 64<=lo -> Pnx P2+36<=lo+T*(P2+3) -> hi+T*(P2+3)+x/2+3*P2+14<=limit P2 ->
 bodyGuard2 21 d r2 x T (returnFields d r2 x) lo hi.
Proof.
 intros P2 d r2 m x T K Gd D Lo Mid Hi.
 pose proof (plain_second k K) as Pl. fold d r2 in Pl.
 pose proof (lin3e734_room.old_enough k K) as Old. fold x in Old.
 assert (Rg:RegA (dP d)) by exact (regA_PL k 2 ltac:(lia)).
 assert (Y:x=thirdDate (thirdLength x)).
 { pose proof (third_tail x ltac:(lia)) as T0. pose proof (Nat.div_mod x 4 ltac:(lia)).
   unfold thirdDate in *. lia. }
 unfold bodyGuard2. cbv zeta. change (dP d) with P2 in *.
 split;[unfold rOK;lia|]. split;[unfold rOK;lia|].
 split. { pose proof (proj1 (regPL k 2 ltac:(lia))) as F. change (976<=P2) in F. lia. }
 split;[exact (second_lined k K)|].
 split. { intros v y h0 P0 x0 V. exact (second_paid_end k v y K V). }
 split. { intros v y p h0 P0 x0 V. exact (second_lean_middle k v y p K V). }
 split. { intros v y h0 P0 x0 D0 g V. exact (second_lean_end k v y K V). }
 split;[exact Gd|]. split;[exact (second_saved_le k x (x/2) T Gd)|].
 split;[|lia].
 refine (lin3f56_shape.bot_none d r2 x _ Rg (proj1 (proj2 Pl)) (lin3e40_w4.lamT_ge 1) Y _).
 intros i I. apply (second_early k i K);[unfold localDate in I;lia|].
 fold x. clear -I. lia.
Qed.
Theorem second_body_guard_any k C lo hi :
 let P2:=Pnx (upperP k) in let d:=secondD k in let r2:=initialUpper k in
 let m:=finalCall C in let x:=horizonX k in let T:=S (m-x) in
 7<=k -> twoGuards k C -> x mod 4<>0 ->
 64<=lo -> Pnx P2+36<=lo+T*(P2+3) -> hi+T*(P2+3)+x/2+3*P2+14<=limit P2 ->
 bodyGuard2 21 d r2 x T (returnFields d r2 x) lo hi.
Proof.
 intros P2 d r2 m x T K Gd D Lo Mid Hi.
 pose proof (Nat.mod_upper_bound x 4 ltac:(lia)) as B.
 destruct (x mod 4) as [|[|[|[|c]]]] eqn:E;[contradiction| | | |lia].
 - exact (second_body_guard1 k C lo hi K Gd E Lo Mid Hi).
 - exact (lin3xs6_z_i24_guard.second_body_guard2 k C lo hi K Gd E Lo Mid Hi).
 - exact (second_body_guard3 k C lo hi K Gd E Lo Mid Hi).
Qed.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
