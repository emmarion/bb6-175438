From BusyCoq Require Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e216_room lin3e359_end lin3e83_law lin3e92_inv lin3e92_crossz lin3e480_early lin3e360_open lin3e358_entry lin3e366_join lin3e371_drain lin3e221_loop lin3e91_chain lin3e20_zone lin3e222_child lin3e223_place lin3e203_ret lin3e370_initial lin3e224_class lin3e494_front lin3e223_cycle lin3e223_return lin3e223_eight lin3e224_rear lin3e495_res lin3e497_join lin3e498_window lin3e498_range lin3e498_band lin3e498_merge lin3e224_cross lin3e224_merge lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition joined28 n Fb R d src :=
 let ka:=level n in let z:=depthD ka in
 exists f W s x u v, let g:=cycleRear ka 12 1 W in
 let y:=upperRemainder ka s g in let a:=newGap ka 20 3 s x in
 let r:=mk6 *> end_train z f R in
 (d-power (next_size (P0K ka))-power z<=Z.of_nat f /\
  2*p4 z<=Z.of_nat W<=120*p4 z)%Z /\
 carryData ka 12 1 s x /\ carryData ka 20 3 u v /\
 (p4 z<=3*Z.of_nat y /\ Z.of_nat y=Z.of_nat (afterChild ka g)-upperCost (upperP ka) s)%Z /\
 (p4 (upperP ka)<=2*Z.of_nat (afterChild ka a))%Z /\
 highBand ka (balanced ka (remT ka 12 3)) /\
 exists rho b, highPaid ka (balanced ka (remT ka 12 3)) rho b /\
 src -[tm]->+ highState ka (from_index (S n) Fb 28) (stripe ka 26 5) (bigToken u v) y r rho b.
Theorem first_high n Fb R d src : 6<=level n ->
 raised28 n Fb R d src -> joined28 n Fb R d src.
Proof.
 intros K (f & W & s & x & u & v & Far & C & V & Y & D & E & H & Path).
 set (ka:=level n) in *. set (z:=depthD ka) in *.
 set (a:=newGap ka 20 3 s x) in *.
 set (y:=upperRemainder ka s (cycleRear ka 12 1 W)) in *.
 set (r:=mk6 *> end_train z f R) in *.
 assert (L:4100<=y).
 { pose proof (proj1 (wideD ka)) as J. fold z in J.
   pose proof (compare_p4 7 z ltac:(unfold upperP,Pnx in J;lia)) as F.
   change (16384<=p4 z)%Z in F. clear - Y F. lia. }
 pose proof (early_band ka 12 1 K ltac:(unfold expOK;lia) ltac:(lia)) as B.
 set (h:=ka+extra ka).
 assert (T:2*S h<=P0K ka).
 { unfold h. pose proof (extra_limits ka). pose proof (pK_big ka ltac:(lia)).
   unfold pK in *. lia. }
 specialize (H (S h) T). rewrite p4_eq in H.
 destruct (moving_merge ka (from_index (S n) Fb 28) (stripe ka 26 5) u v a y r h (ka+5)
   (upper_res ka 12 1 (S h)) ltac:(lia) (proj1 V) L (eq_ind_r (highBand ka) B E)
   H (choose_high ka K)) as (rho & b & Paid & Step).
 rewrite E in Paid.
 exists f,W,s,x,u,v. split;[exact Far|]. split;[exact C|]. split;[exact V|].
 split;[exact Y|]. split;[exact D|]. split;[exact B|]. exists rho,b. split;[exact Paid|].
 eapply progress_trans;[exact Path|exact Step].
Qed.
Theorem regular_high n gd R e :
 let ka:=level n in
 6<=ka -> throughD ka (depthD ka)+3<=e -> room_after n gd (3*p4 e)%Z ->
 joined28 n (Fb1R (S n)) R (3*p4 e)%Z (start_regular n gd R).
Proof.
 intros ka K D G. exact (first_high n _ _ _ _ K (regular_rise n gd R e K D G)).
Qed.
