From L3 Require lin3e53_q3d lin3z02_arrival_run.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e72_ind lin3e91_irr lin3e201_law lin3e202_path lin3e202_five lin3e202_blank lin3e202_pay lin3e203_five lin3e248_opening.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem blank_interval : opening_bounds 1 (N.to_nat rear) beyond.
Proof.
 destruct lin3z02_arrival_run.arrival as (gd & D & R).
 apply (opening_interval 1 0%N (Z.to_N (Fb1I 3 (seqL 2) lin3e53_q3d.q3_Fb (dtsN 3924)))
   gd (N.to_nat rear) beyond eq_refl D).
 - rewrite five_t. exact actual_room.
 - exact room_five.
 - unfold at_B. rewrite five_t. replace (front 3922) with 11773 by (vm_compute;reflexivity).
   exact R.
Qed.
