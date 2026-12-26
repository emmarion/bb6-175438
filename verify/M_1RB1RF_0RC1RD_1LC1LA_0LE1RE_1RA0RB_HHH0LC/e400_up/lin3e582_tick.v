From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e19_cert lin3e20_zone lin3e27_law.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e34_tr lin3e503_direct lin3e41_tow lin3e257_div lin3e230_cost lin3e30_e2c lin3e35_cst lin3e36_deb lin3e525_tick lin3e582_raw lin3e582_route lin3e577_tick.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition reserved d u g gf :=
 let P:=dP d in
 route P u g /\ 0<=thirdGap P gf /\
 2<=token P u g /\ B0of P (dM d)<=token P u g-2.
Theorem reserved_up d r rs g gf z z' :
   budgeted d r rs -> readyGap d (rs,sixGap (dP d),Some g,Some gf) ->
   merge_test (dP d) (dD0 d) (lastPaid (dP d) r rs) ->
   reserved d (lastPaid (dP d) r rs) g gf ->
   goesUp (Pnx (dP d)) (further (dP d) (lastPaid (dP d) r rs) g gf) z z' ->
   goesUp (dP d) r (lvOf (dP d) (rs,sixGap (dP d),Some g,Some gf)::z)
     (lvOf (dP d) (afterCarry (dP d) r rs g)::z').
Proof.
 intros [D [K L]] B F J IH X.
 set (P:=dP d) in *. set (u:=lastPaid P r rs) in *.
   destruct J as ((Y & W & C) & A & E & R).
   assert (T0:debB (2*P+3)=true) by (apply debB_all;lia).
   assert (H0:0<=U16' P) by (rewrite U16'_fast;apply hu16c_gen;lia).
   destruct (exact_fees P u g) as (X1 & X2).
   assert (J:B0of P (dM d)<=Z.of_N (Z.to_N (token P u g)-2)).
   { change (B0of P (dM d)<=token P u g-2) in R. clear - R. lia. }
   exact (proj1 (paid_carry (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D K X r rs g gf z
      (Z.to_N (token P u g)) z' B L T0
      F Y W C A H0 _ _ X1 X2 (IH (token P u g)) J)).
Qed.
