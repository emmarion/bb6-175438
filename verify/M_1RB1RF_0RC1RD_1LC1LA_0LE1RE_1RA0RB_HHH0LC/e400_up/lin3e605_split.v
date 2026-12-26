From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e605_rear lin3e403_walk lin3e233_mark lin3e233_middle lin3e394_cross lin3e401_scale lin3e400_mass lin3e476_step lin3e96_ind lin3e394_odd lin3e366_train lin3e233_train lin3e203_ret lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition farSize (bare:bool) u := if bare then u-1 else u-2.
Definition rearExit (bare:bool) q p u b I j left dst :=
 if bare then one_done q p (u-1) b I j left dst
 else paid_out q p (u-2) I b j left dst.
Definition keptLeaf bare u q p b src left (a:N*N) dst :=
 exists j,let I:=atOdd q (fst a) (snd a) in
 lin3e233_middle.middle q I /\
 before_drop q (p-2) I j left b (right_at bare u) src /\
 (if andb bare (Nat.ltb (b mod 4) 2) then high_contact q p b (right_at bare u) dst
  else rearExit bare q p u b I j left dst).
Theorem rear_split bare u q p b c left a m G :
 scales3 q (p-2) -> 2<=u ->
 (power p<=Z.of_nat b<=p4 (z3 q (p-2)))%Z ->
 far_scale (sizeD q (p-2)) (farSize bare u) ->
 after_db q p b (right_at bare u) c left a m G ->
 exists dst,c -[tm]->* dst /\ keptLeaf bare u q p b c left (a,G) dst.
Proof.
 intros Scale U B D W.
 pose proof W as (X & _ & Mid & Before).
 match type of Before with before_drop _ _ _ ?j _ _ _ _ => set (J:=j) in Before end.
 destruct bare.
 - destruct (Nat.ltb (b mod 4) 2) eqn:L.
   + destruct (cross_contact _ _ _ _ _ _ _ _ _ Scale B W) as (dst & R & H).
     exists dst. split;[exact R|]. exists J. rewrite L. exact (conj Mid (conj Before H)).
   + destruct (take_one q p (u-1) b c left _ J Scale D (proj2 B)
        (proj1 (Nat.ltb_ge _ _) L) Mid Before) as (dst & R & H).
     exists dst. split;[exact R|]. exists J. rewrite L. exact (conj Mid (conj Before H)).
 - pose proof Before as F.
   change (right_at false u) with (farS (FarO u)) in F.
   replace (FarO u) with (FarO (S (S (u-2)))) in F by (f_equal;lia).
   destruct (costed q p (u-2) _ b J left c Scale D (proj2 B) Mid F) as (dst & T & End).
   exists dst. split;[exact (progress_evstep _ _ _ T)|].
   exists J. exact (conj Mid (conj Before End)).
Qed.
