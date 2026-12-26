From L3 Require lin3e136_foldv lin3e221_loop lin3e371_tower lin3e373_cost lin3e476_entries lin3e476_step lin3e502_close lin3e573_guard lin3e584_plan lin3e584_space lin3e596_reserve lin3e618_range lin3e683_fold lin3e683_rank lin3e684_fund.
From Coq Require Import Arith Lia ZArith NArith List.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e373_cost lin3e476_step lin3e573_guard lin3e584_plan lin3e596_reserve lin3e618_range.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude lin3e597_height.contactHeight reserve_at.
From L3 Require Import lin3e584_space lin3e476_entries lin3e371_tower lin3e502_close lin3e683_rank lin3e683_fold lin3e136_foldv.
Local Open Scope nat_scope.
Local Opaque lin3e681_scale.leafAt countItems lin3e605_dispatch.inRange nextHeight.
From L3 Require Import lin3e684_fund lin3e136_foldv.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 vsweepV lin3e608_fold.mass rank longReserve reserve_fits.
From L3 Require Import lin3e136_foldv.
Local Open Scope nat_scope.
Local Opaque lin3e606_gate.LevelInv lin3e618_gap.entryGap lin3e626_kind.suffix.
Local Open Scope nat_scope.
Local Transparent rank longReserve reserve_fits.
Definition funded m t u :=
 longReserve m t u /\ altitude (level m) 1+3<=reserve_at t u.
Lemma reserve_depth m t u z :
 let k:=level m in 8<=k -> 1<=z -> k-8<=z ->
 altitude k z+80<=reserve_at t u -> funded m t u.
Proof.
 intros k K Z0 D L. pose proof (altitude_mono k 0 z ltac:(lia)) as F.
 change (nextHeight k<=altitude k z) in F.
 pose proof (altitude_mono k 1 z Z0) as G.
 destruct (reserve_prices k) as [A B].
 pose proof (jump_formula k) as J. fold (jump_at k) in J.
 pose proof (tower_formula k) as T.
 assert (U:reserve_at t u<=u).
 { destruct t;[rewrite <-reserve_true|rewrite <-reserve_false];lia. }
 unfold funded,longReserve,reserve_fits. fold k. split;[|lia].
 split;[repeat split;lia|]. split;[lia|]. split;[lia|]. split.
 - intros i H. pose proof (altitude_mono k i z ltac:(lia)). lia.
 - intros g H. apply range_test in H.
   destruct H as (_ & E & _). unfold sizeLimit in E. fold k in E. lia.
Qed.
Lemma price_from_rank m z xs s kind hd u I :
 let k:=level m in 8<=k -> 1<=z -> k-8<=z ->
 altitude k z+100<=rank s+countItems xs ->
 vsweepV s xs=Some (kind,hd,u,I) -> forall t,funded m t u.
Proof.
 intros k K H D L E t. apply (reserve_depth m t u z K H D). fold k.
 pose proof (proj1 (sweep_rank _ _ _ E)) as B.
 cbn [rank] in B.
 destruct t;[rewrite <-reserve_true|rewrite <-reserve_false];destruct kind;lia.
Qed.
