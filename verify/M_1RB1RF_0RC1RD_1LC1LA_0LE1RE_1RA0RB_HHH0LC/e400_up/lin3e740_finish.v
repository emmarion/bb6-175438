From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e126_foldz lin3e131_foldw lin3e136_foldv lin3e221_loop lin3e233_pass lin3e584_plan lin3e608_fold lin3e626_kind lin3e683_fold lin3e683_rank lin3e684_advance lin3e714_reserve lin3e714_train lin3e721_restore lin3e727_six lin3e739_loose lin3e740_end lin3e740_test lin3e740_train lin3e93_sweep lin3r_rules.
From Coq Require Import Arith Lia ZArith NArith List.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e584_plan lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude lin3e597_height.contactHeight lin3e476_step.reserve_at.
From L3 Require Import lin3e683_rank lin3e683_fold lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e681_scale.leafAt countItems lin3e605_dispatch.inRange lin3e573_guard.nextHeight.
From L3 Require Import lin3e608_fold lin3e105_skel lin3e136_foldv lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque p4 vsweepV mass rank lin3e684_fund.longReserve lin3e502_close.reserve_fits.
From L3 Require Import lin3e626_kind lin3b2_rle lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e681_map.outDigit lin3e681_map.outGap lin3e599_paid.restored lin3e606_gate.LevelInv lin3e618_gap.entryGap suffix.
From L3 Require Import lin3e684_advance lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e684_fund.longReserve lin3e502_close.reserve_fits.
From L3 Require Import lin3e714_reserve lin3e714_train lin3e740_train lin3e740_end lin3e721_restore lin3e740_test lin3e739_loose lin3e233_pass lin3e131_foldw lin3e126_foldz lin3e727_six lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent vsweepV rank.
Definition finalItems P p := [VW (WO (ZO (lastObj p (finishPay P))))].
Lemma read_markers P q p b s :
 trainRoom P q p -> funding 16 false P q b s ->
 exists a,vsweepV s (finalItems P p)=Some a /\
 margin 16 (p4 P) KV 1 (endSize q p) (rN (N.of_nat (finishPay P))) a.
Proof.
 intros Room H. destruct (tail_end 16 P q p b s ltac:(lia) Room H) as (a & E & A).
 exists a. split;[|exact A].
 change (match vobj s (lastObj p (finishPay P)) with |Some x=>Some x |None=>None end=Some a).
 rewrite E. reflexivity.
Qed.
Theorem finish_markers m z P q p b R c :
 let k:=level m in let u:=endSize q p in
 8<=k -> 1<=z -> k-8<=z -> altitude k z+100<=q ->
 trainRoom P q p -> paidEnd m u ->
 c0 -[tm]->+ c -> suffix DeathTrain p=den R 0inf ->
 atRear m 16 P q b R c ->
 exists dst T I,c -[tm]->+ dst /\ afterSweep m false u T I dst.
Proof.
 intros k u K Z0 A Y Room D Start Tail (s & W & G & t & F & H & E).
 destruct (read_markers _ _ _ _ _ Room F) as (a & V & Good).
 destruct Room as (L & B & Q & U).
 assert (X:u<=limit P) by (unfold u,endSize,limit in *;rewrite Nat.pow_2_r in U|-*;nia).
 set (T:=mass s W G t (ilenV (finalItems P p))).
 destruct (marker_test m T P u _ a ltac:(lia) ltac:(unfold u,endSize;lia) X D Good) as (I & Tests).
 assert (J:q<=rank s).
 { destruct s as [[[j hd] y] val]. destruct F as [(_ & _ & -> & _) _]. cbn [rank]. lia. }
 assert (Eq:c=counted m s W G t (itemsV (finalItems P p))).
 { unfold counted in *. rewrite E,<-Tail.
   rewrite <-(proj1 (rear_matches p _ _ (trainItem p (finishPay P)))). reflexivity. }
 destruct (rank_return m z (finalItems P p) s W G t a false u I c K Z0 A ltac:(unfold k in Y;lia) Start Eq H V Tests)
   as (dst & Path & End).
 exists dst,T,I. exact (conj Path End).
Qed.
