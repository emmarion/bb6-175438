From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3e35_kap lin3e36_res lin3e137_cnt.
Import ListNotations.
From L3 Require Import lin3e196_born lin3e213_train lin3e9_inv lin3e115_entry lin3e361_train lin3e213_contact lin3e360_open lin3e362_room lin3e362_gate lin3e360_head lin3e363_early lin3e220_merge lin3e220_choice lin3e220_boundary lin3e213_pair lin3e363_gap lin3e222_guard lin3e363_sign lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition hit12 ka i w rho n l r :=
 let q:=sizeM ka in let d:=signedM ka i 3 w in let B:=massM ka rho n w in
 let Y:=childTest ka i 3 w in
 (100*p4 (PK ka)<=d /\ 0<Y /\ 2*Y<=5*p4 q)%Z /\
 (1<=atJ q d)%N /\ ready q d B /\
 mergedM ka l (kept ka i) w r rho n -[tm]->*
 point q d B (ls l (btoks (kept ka i))) r.
Theorem contact12 ka a c g rho n l r :
 3<=ka -> 5<=i0K ka -> can_enter ka a -> exceeds ka a ->
 birth_cost (P0K ka) c -> Z.of_nat g=creditA ka 4 a c ->
 short_space (PK ka) g ->
 let i:=i8K ka a in let w:=rear10 ka a g in
 4100<=w -> paidM ka i 3 rho n -> hit12 ka i w rho n l r.
Proof.
 intros H J C E F G S1 i w W T.
 destruct (falls_short ka a c g H J C E F G S1) as (D & Y). fold i w in D,Y.
 pose proof (four_pos (PK ka)).
 pose proof (choose_merge ka i 3 rho n w l (kept ka i) 0 r T ltac:(lia)) as P.
 cbv zeta in P. destruct P as (R & Bound & _).
 destruct (select_contact _ _ _ _ _ _ _ Bound) as (A & _ & _ & B).
 assert (L:(0<signedM ka i 3 w)%Z) by lia.
 split.
 - split;[exact D|]. split;[exact Y|]. destruct T as (_ & _ & _ & _ & M).
   pose proof (child_short ka i 3 w H) as K. unfold signedM in K. lia.
 - exact (conj (proj1 A L) (conj (B L) R)).
Qed.
Lemma before12 m Fb a : i8K (S m+2) a=10 ->
 from_index m Fb 10 = pair12 (S m+2) a (from_index m Fb 12).
Proof.
 intro I. unfold from_index,pair12. rewrite I.
 replace (cntA m false-10) with (S (S (cntA m false-12)))
  by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);lia). reflexivity.
Qed.
