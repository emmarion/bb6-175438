From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e476_step lin3e514_deficit lin3e565_seed lin3e584_plan lin3e596_reserve lin3e606_gate lin3e618_gap lin3e618_low lin3e618_room lin3e681_map lin3e684_advance lin3e687_row lin3e694_law lin3e756_wide lin3e757_bound lin3e93_sweep.
From Coq Require Import Arith Lia ZArith NArith List String.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e584_plan lin3e687_row lin3e221_loop lin3e476_step lin3e606_gate lin3e694_law lin3e93_sweep.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque LevelInv altitude p4 lin3e605_dispatch.inRange lin3e686_select.startDepth lin3e643_bridge.at_frame lin3e689_law.occupiedAt driveReturn.
From L3 Require Import lin3e681_map lin3e684_advance lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e626_kind.suffix lin3e740_train.trainRoom lin3e740_train.endSize afterSweep lin3e681_scale.leafAt.
From L3 Require Import lin3e20_zone lin3e618_low lin3e618_room lin3e618_gap lin3e756_wide lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque dbAt.
From L3 Require Import lin3e757_bound lin3e596_reserve lin3e514_deficit lin3e223_place lin3e565_seed lin3e35_kap lin3e93_sweep.
Local Open Scope nat_scope.
Definition upperLimit k z (early:bool) :=
 if early then dbAt k z+2 else altitude k (S z).
Definition outputRoute z (early:bool) :=
 if early then Early else if Nat.eqb z 0 then Outer else Inner.
Definition sweepRoom m z (early:bool) t u P :=
 let k:=level m in
 if early then z+6<=k /\ driveSize k z t u /\ P+8<=dbAt k z+2
 else ceiling m z t u P.
Lemma scale_room m z early t u P :
 sweepRoom m z early t u P -> P+8<=upperLimit (level m) z early.
Proof.
 destruct early;unfold sweepRoom,ceiling,upperLimit;cbv zeta;tauto.
Qed.
Lemma reserve_floor m t u g r c :
 LevelInv m t u g r c -> S (P0K (level m))<=u.
Proof.
 intros (_ & _ & _ & _ & _ & H & _).
 pose proof (proj2 (reserve_prices (level m))) as Size.
 unfold thirdSize,upstairs,upperP,Pnx,PK in Size. unfold reserve_at in H. lia.
Qed.
Theorem span_all m z early t u P T I dst :
 let e:=upperLimit (level m) z early in
 sweepRoom m z early t u P -> (Z.of_nat T<=p4 (e-4))%Z -> (I<=p4 (S u))%Z ->
 afterSweep m t u T I dst ->
 Wide m t u (outGap m t u T I) (outDigit t T I) z (outputRoute z early) dst.
Proof.
 destruct early;[|exact (span_renew m z t u P T I dst)].
 intros e (K & H & _) A B (E & Inv & _).
 pose proof (change_cap t u).
 pose proof (small_offset m u (reserve_floor _ _ _ _ _ _ Inv)).
 assert (U:u+5<=e) by (unfold e,upperLimit;pose proof (proj2 H);lia).
 pose proof (total_room u e T U A).
 split;[exact Inv|]. split;[exact K|]. split;[exact H|].
 rewrite E. unfold entryGap.
 replace (dbAt (level m) z-1) with (e-3) by (unfold e,upperLimit;lia).
 lia.
Qed.
