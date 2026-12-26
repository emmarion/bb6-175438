From BusyCoq Require Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e359_end lin3e92_inv lin3e9_unit lin3e480_early lin3e360_open lin3e358_entry lin3e366_join lin3e371_drain lin3e221_loop lin3e91_chain lin3e222_child lin3e223_place lin3e203_ret lin3e224_class lin3e494_front lin3e223_cycle lin3e222_pair lin3e223_lower lin3e223_return lin3e223_eight lin3e224_rear lin3e496_join lin3e497_up lin3e497_norm lin3e497_balance lin3e495_class lin3e495_res lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem relay_balance ka i t s x u v :
 (6<=ka)%nat -> (2*(2+t)+5<=i /\ i+14<=12*ka)%nat ->
 carryData ka i t s x -> carryData ka (i+8) (S (S t)) u v ->
 let a:=newGap ka (i+8) (S (S t)) s x in
 let B:=Z.of_nat (afterChild ka a)-Z.of_N (bOf (above ka) u) in
 B=balanced ka (remT ka i (2+t)) /\
 forall w, (2*w<=P0K ka)%nat -> B mod p4 w=upper_res ka i t w.
Proof.
 intros K H A C a B.
 assert (E:B=balanced ka (remT ka i (2+t))).
 { unfold B,a. rewrite (direct_balance ka i t (i+8) (S (S t)) s x u v K ltac:(lia) ltac:(lia) A C).
   unfold balanced. rewrite (shift_direct ka i t ltac:(lia) ltac:(unfold expOK;lia)). reflexivity. }
 split;[exact E|]. intros w W. rewrite E. apply upper_residue;try lia. unfold shift_exp. lia.
Qed.
Local Open Scope nat_scope.
Definition raised28 n Fb R d src :=
 let ka:=level n in let z:=depthD ka in
 exists f W s x u v, let g:=cycleRear ka 12 1 W in
 let y:=upperRemainder ka s g in let a:=newGap ka 20 3 s x in
 let r:=nextRear ka y (mk6 *> end_train z f R) in
 let B:=(Z.of_nat (afterChild ka a)-Z.of_N (bOf (above ka) u))%Z in
 (d-power (next_size (P0K ka))-power z<=Z.of_nat f /\
  2*p4 z<=Z.of_nat W<=120*p4 z)%Z /\
 carryData ka 12 1 s x /\ carryData ka 20 3 u v /\
 (p4 z<=3*Z.of_nat y /\ Z.of_nat y=Z.of_nat (afterChild ka g)-upperCost (upperP ka) s)%Z /\
 (p4 (upperP ka)<=2*Z.of_nat (afterChild ka a))%Z /\
 B=balanced ka (remT ka 12 3) /\
 (forall w, 2*w<=P0K ka -> (B mod p4 w)%Z=upper_res ka 12 1 w) /\
 src -[tm]->+ ascent ka (from_index (S n) Fb 28) (stripe ka 26 5) u v a r.
Theorem second_rise n Fb R d src : 6<=level n ->
 paid28 n Fb R d src -> raised28 n Fb R d src.
Proof.
 intros K (f & W & s & x & Far & C & U & (L & G) & (H & D) & rho & b & M & Path).
 set (ka:=level n) in *. set (z:=depthD ka) in *.
 set (a:=newGap ka 20 3 s x) in *.
 set (r:=nextRear ka (upperRemainder ka s (cycleRear ka 12 1 W)) (mk6 *> end_train z f R)) in *.
 destruct (second_ascent ka (produced ka 20 3) rho b a (from_index (S n) Fb 28)
    (stripe ka 26 5) r K L M G H) as (_ & u & v & V & Rise).
 destruct (relay_balance ka 12 1 s x u v K ltac:(lia) C V) as (E & T).
 exists f,W,s,x,u,v. split;[exact Far|]. split;[exact C|]. split;[exact V|].
 split;[exact U|]. split;[exact D|]. split;[exact E|]. split;[exact T|].
 eapply progress_trans;[exact Path|exact Rise].
Qed.
Theorem regular_rise n gd R e :
 let ka:=level n in
 6<=ka -> throughD ka (depthD ka)+3<=e -> room_after n gd (3*p4 e)%Z ->
 raised28 n (Fb1R (S n)) R (3*p4 e)%Z (start_regular n gd R).
Proof.
 intros ka K D G. exact (second_rise n _ _ _ _ K (regular_relay n gd R e K D G)).
Qed.
