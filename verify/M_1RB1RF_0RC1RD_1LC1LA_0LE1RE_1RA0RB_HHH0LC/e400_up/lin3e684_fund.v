From L3 Require lin3e136_foldv lin3e221_loop lin3e371_tower lin3e373_cost lin3e476_entries lin3e476_step lin3e502_close lin3e573_guard lin3e584_plan lin3e584_space lin3e596_reserve lin3e605_dispatch lin3e618_range lin3e681_scale lin3e683_fold lin3e683_rank lin3e684_depth.
From Coq Require Import Arith Lia ZArith NArith List.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e373_cost lin3e476_step lin3e573_guard lin3e584_plan lin3e596_reserve lin3e605_dispatch lin3e618_range.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude lin3e597_height.contactHeight reserve_at.
From L3 Require Import lin3e681_scale lin3e584_space lin3e476_entries lin3e371_tower lin3e502_close lin3e684_depth lin3e683_rank lin3e683_fold lin3e136_foldv.
Local Open Scope nat_scope.
Local Opaque leafAt countItems inRange nextHeight.
Definition longReserve m t u :=
 let k:=level m in let e:=reserve_at t u in
 reserve_fits m t u /\ 64<=u /\ nextHeight k+3<=e /\
 (forall z,z<=k-8 -> altitude k z+3<=e) /\
 (forall g,~inRange k t u g).
Lemma depth_fits m t u :
 let k:=level m in 9<=k -> altitude k (k-8)+80<=reserve_at t u ->
 longReserve m t u.
Proof.
 intros k K D. pose proof (altitude_mono k 0 (k-8) ltac:(lia)) as F.
 change (nextHeight k<=altitude k (k-8)) in F.
 destruct (reserve_prices k) as [A B].
 pose proof (jump_formula k) as J. fold (jump_at k) in J.
 pose proof (tower_formula k) as T.
 assert (U:reserve_at t u<=u).
 { destruct t;[rewrite <-reserve_true|rewrite <-reserve_false];lia. }
 unfold longReserve,reserve_fits. fold k.
 split;[repeat split;lia|]. split;[lia|]. split;[lia|]. split.
 - intros z Z0. pose proof (altitude_mono k z (k-8) Z0). lia.
 - intros g G. apply range_test in G.
   destruct G as (_ & E & _). unfold sizeLimit in E. fold k in E.
   pose proof (altitude_mono k 1 (k-8) ltac:(lia)). lia.
Qed.
Lemma sweep_deep n xs s kind hd u I :
 let k:=level n in 8<=k -> leafAt k<=rank s+countItems xs ->
 vsweepV s xs=Some (kind,hd,u,I) -> forall t,longReserve (S n) t u.
Proof.
 intros k K L E t. apply depth_fits. change (9<=S k). lia.
 change (altitude (S k) (S k-8)+80<=reserve_at t u).
 replace (S k-8) with (k-7) by lia.
 pose proof (depth_margin k K). pose proof (proj1 (sweep_rank _ _ _ E)) as B.
 cbn [rank] in B.
 destruct t;[rewrite <-reserve_true|rewrite <-reserve_false];destruct kind;lia.
Qed.
