(* lin3xs6_z_v11_train: lin3v11_train WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v11_train. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e136_foldv lin3e221_loop lin3e584_plan lin3e608_fold lin3e618_counter lin3e626_kind lin3e681_map lin3e683_fold lin3e683_rank lin3e684_advance lin3e714_train lin3xs6_z_e714_train lin3e721_restore lin3e740_end lin3xs6_z_e740_end lin3e740_finish lin3e740_test lin3e740_train lin3xs6_z_e740_train lin3e756_wide lin3e757_bound lin3e769_width lin3i42_markers lin3xs6_z_i42_markers lin3i44_wake lin3xs6_z_i44_wake lin3r_rules lin3v11_markers lin3xs6_z_v11_markers.
From Coq Require Import Arith Lia ZArith NArith List.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e584_plan.
From L3 Require Import lin3e683_rank lin3e683_fold lin3e136_foldv.
From L3 Require Import lin3e608_fold lin3e136_foldv.
Import ListNotations.
From L3 Require Import lin3e681_map lin3e626_kind lin3b2_rle lin3e136_foldv.
From L3 Require Import lin3e684_advance.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3e740_train lin3xs6_z_e740_train lin3e740_end lin3xs6_z_e740_end lin3e721_restore lin3e740_test.
From L3 Require Import lin3e740_finish lin3e757_bound lin3e756_wide lin3e618_counter.
From L3 Require Import lin3e769_width.
From L3 Require Import lin3v11_train.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude lin3e597_height.contactHeight lin3e476_step.reserve_at.
Local Open Scope nat_scope.
Local Opaque lin3e681_scale.leafAt countItems lin3e605_dispatch.inRange lin3e573_guard.nextHeight.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 vsweepV mass rank lin3e684_fund.longReserve lin3e502_close.reserve_fits.
Local Open Scope nat_scope.
Local Opaque outDigit outGap lin3e599_paid.restored lin3e606_gate.LevelInv lin3e618_gap.entryGap suffix.
Local Open Scope nat_scope.
Local Transparent lin3e684_fund.longReserve lin3e502_close.reserve_fits.
Local Open Scope nat_scope.
Local Transparent vsweepV rank.
Local Open Scope nat_scope.
Local Transparent mass.
Local Open Scope nat_scope.
Theorem markers_allG r early m z j P q p b R c :
 let k:=level m in let u:=endSize q p in
 (1<=r<=r)%Z ->
 8<=k -> 1<=z -> k-8<=z -> altitude k z+100<=q ->
 trainRoom P q p -> paidEnd m u ->
 c0 -[tm]->+ c -> suffix DeathTrain p=den R 0inf ->
 sweepRoom m j early false u P -> lin3xs6_z_i44_wake.measuredRearR r (upperLimit k j early) m P q b R c ->
 exists dst T I,c -[tm]->+ dst /\ afterSweep m false u T I dst /\
 Wide m false u (outGap m false u T I) (outDigit false T I) j (outputRoute j early) dst.
Proof.
 intros k u Rr K Z0 A Y Room D Start Tail Bound (s & W & G & t & F & H & E & Cap).
 destruct (lin3xs6_z_i42_markers.read_markersR r _ _ _ _ _ ltac:(lia) Room F) as (a & V & Good).
 pose proof (marker_length P q p Room) as ML.
 destruct Room as (L & B & Q & U).
 assert (X:u<=limit P) by (unfold u,endSize,limit in *;rewrite Nat.pow_2_r in U|-*;nia).
 set (T:=mass s W G t (ilenV (finalItems P p))).
 destruct (lin3xs6_z_v11_markers.marker_testG r m T P u _ a Rr ltac:(lia) ltac:(unfold u,endSize;lia) X D Good) as (I & Tests).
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
 refine (span_all m j early false u P T I dst Bound _ (gate_counter _ _ _ _ _ _ Gate) End).
 exact (paid_length P (upperLimit k j early) (span s W G t) _ (scale_room m j early _ _ _ Bound) Cap ML).
Qed.
