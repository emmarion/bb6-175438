From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e136_foldv lin3e221_loop lin3e584_plan lin3e608_fold lin3e618_counter lin3e626_kind lin3e681_map lin3e683_fold lin3e683_rank lin3e684_advance lin3e714_train lin3e721_restore lin3e740_end lin3e740_finish lin3e740_test lin3e740_train lin3e756_wide lin3e757_bound lin3r_rules.
From Coq Require Import Arith Lia ZArith NArith List.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e584_plan.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude lin3e597_height.contactHeight lin3e476_step.reserve_at.
From L3 Require Import lin3e683_rank lin3e683_fold lin3e136_foldv.
Local Open Scope nat_scope.
Local Opaque lin3e681_scale.leafAt countItems lin3e605_dispatch.inRange lin3e573_guard.nextHeight.
From L3 Require Import lin3e608_fold lin3e136_foldv.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 vsweepV mass rank lin3e684_fund.longReserve lin3e502_close.reserve_fits.
From L3 Require Import lin3e681_map lin3e626_kind lin3b2_rle lin3e136_foldv.
Local Open Scope nat_scope.
Local Opaque outDigit outGap lin3e599_paid.restored lin3e606_gate.LevelInv lin3e618_gap.entryGap suffix.
From L3 Require Import lin3e684_advance.
Local Open Scope nat_scope.
Local Transparent lin3e684_fund.longReserve lin3e502_close.reserve_fits.
From L3 Require Import lin3e714_train lin3e740_train lin3e740_end lin3e721_restore lin3e740_test.
Local Open Scope nat_scope.
Local Transparent vsweepV rank.
From L3 Require Import lin3e740_finish lin3e757_bound lin3e756_wide lin3e618_counter.
Local Open Scope nat_scope.
Local Transparent mass.
Theorem measured_markers m z j P q p b R c :
 let k:=level m in let u:=endSize q p in
 8<=k -> 1<=z -> k-8<=z -> altitude k z+100<=q ->
 trainRoom P q p -> paidEnd m u ->
 c0 -[tm]->+ c -> suffix DeathTrain p=den R 0inf ->
 ceiling m j false u P -> measuredRear (altitude k (S j)) m P q b R c ->
 exists dst T I,c -[tm]->+ dst /\ afterSweep m false u T I dst /\
 Wide m false u (outGap m false u T I) (outDigit false T I) j (if j =? 0 then Outer else Inner) dst.
Proof.
 intros k u K Z0 A Y Room D Start Tail Bound (s & W & G & t & F & H & E & Cap).
 destruct (read_markers _ _ _ _ _ Room F) as (a & V & Good).
 pose proof (marker_length P q p Room) as ML.
 destruct Room as (L & B & Q & U).
 assert (X:u<=limit P) by (unfold u,endSize,limit in *;rewrite Nat.pow_2_r in U|-*;nia).
 set (T:=mass s W G t (ilenV (finalItems P p))).
 destruct (marker_test m T P u _ a ltac:(lia) ltac:(unfold u,endSize;lia) X D Good) as (I & Tests).
 assert (J:q<=rank s).
 { destruct s as [[[kk hd] y] val]. destruct F as [(_ & _ & -> & _) _]. cbn [rank]. lia. }
 assert (Eq:c=counted m s W G t (itemsV (finalItems P p))).
 { unfold counted in *. rewrite E,<-Tail.
   rewrite <-(proj1 (rear_matches p _ _ (trainItem p (finishPay P)))). reflexivity. }
 destruct (rank_return m z (finalItems P p) s W G t a false u I c K Z0 A ltac:(unfold k in Y;lia) Start Eq H V Tests)
   as (dst & Path & End).
 exists dst,T,I. split;[exact Path|]. split;[exact End|].
 pose proof (proj2 (rank_gate m z (finalItems P p) s W G t a false u I K Z0 A
   ltac:(unfold k in Y;lia) H V Tests)) as Gate.
 refine (span_renew m j false u P T I dst Bound _ (gate_counter _ _ _ _ _ _ Gate) End).
 exact (paid_length P (altitude k (S j)) (span s W G t) _ (proj2 (proj2 (proj2 Bound))) Cap ML).
Qed.
