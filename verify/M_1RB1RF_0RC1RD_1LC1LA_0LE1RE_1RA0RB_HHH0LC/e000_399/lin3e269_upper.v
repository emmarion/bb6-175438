From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e35_mwin lin3e15_cross.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e267_law lin3e269_low lin3e269_high lin3e269_suffix.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem upper_word ka i a d X h :
 (3<=ka)%nat -> (3<=i)%nat -> shape a d ->
 Z.of_N X=(a*target ka i+d)%Z -> (h<=ka+2*i+8)%nat ->
 okb (lowW X h)=true /\
 exists s, okGS (lowW X h)=Some (LpN h,s) /\
   4^N.of_nat (S h) <= 3*s + X + 4*N.of_nat h + 4.
Proof.
 intros K I0 W E L.
 assert (C:forall j,(1<=j<=h)%nat -> clearance (Z.of_N X) j).
 { intros j J. rewrite E. exact (all_clear ka i a d j K I0 W ltac:(lia)). }
 destruct (safe_word X h C) as (s & R & H).
 split.
 - apply (okS_okb _ (LpN h) s). rewrite ordinary_tests by apply NF_lowW. exact R.
 - exists s. split;[exact R|].
   unfold strong in H. rewrite lin3r20_jumpc.lowW_length in H.
   pose proof (Tv_lowW X h).
   pose proof (N.mod_le X (4^N.of_nat (S h)) ltac:(apply N.pow_nonzero;lia)).
   lia.
Qed.
