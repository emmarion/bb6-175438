From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e9_unit lin3e360_open lin3e221_loop lin3e222_child lin3e494_front lin3e224_rear lin3e500_amount lin3e492_quick lin3e506_follow lin3e506_cycle lin3e227_relay.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition onStripe n Fb src i t r :=
 let ka:=level n in let b:=i+8 in let u:=S (S t) in let g:=saved_gap ka i t in
 amount_ok ka b u /\
 exists s m, carryData ka b u s m /\
 (Z.of_nat (afterChild ka g)-Z.of_N (bOf (above ka) s))%Z=balanceAt ka i t /\
 src -[tm]->+ ascent ka (from_index (S n) Fb (i+16)) (stripe ka (b+6) (S (S u))) s m g r.
Definition stripeGate ka b u :=
 let j:=b+8 in let t:=S (S u) in
 lowerTrail ka j t /\ lowerCycle ka j t /\
 exists d, 2*S (ka+d)<=P0K ka /\ next_test_at ka j (2+t) d=true.
