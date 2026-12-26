From BusyCoq Require TM.
From L3 Require lin3e53_q3d lin3z02_arrival_run.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e96_ind.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e72_ind lin3e91_irr lin3e201_law lin3e201_apply lin3e202_path lin3e202_five lin3e202_blank lin3e202_pay lin3e203_five lin3e356_opening lin3e354_birth lin3e328_opening lin3e356_blank.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem blank_sum :
 open_sum 1 (N.to_nat rear) beyond c0 bottom5 blank_width.
Proof.
 destruct lin3z02_arrival_run.arrival as (gd & D & R).
 assert (F:needed (t0 1)<=N.to_nat rear) by (rewrite five_t;exact actual_room).
 assert (P:c0 -[tm]->+ DthAt 2 (Z.to_N (Fb1I 3 (seqL 2) lin3e53_q3d.q3_Fb (dtsN 3924))) true gd
    (at_B 1 (N.to_nat rear) beyond)).
 { unfold at_B. rewrite five_t. replace (front 3922) with 11773 by (vm_compute;reflexivity). exact R. }
 destruct (opening_mass 1 0%N _ gd (N.to_nat rear) beyond c0 eq_refl D F room_five P)
   as (c & A & T).
 rewrite D, (birth_round (P0K 5) c (base_pos 5) A) in T. exact T.
Qed.
