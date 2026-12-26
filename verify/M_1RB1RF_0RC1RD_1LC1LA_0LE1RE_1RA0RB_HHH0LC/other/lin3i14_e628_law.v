From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3i14_e626_law lin3e221_loop lin3e224_rear lin3e279_rows lin3e422_light lin3e514_deficit lin3e525_depth lin3e526_path lin3e529_join lin3e540_touch lin3e546_gate lin3e548_count lin3e549_bounds lin3e555_age lin3e578_head lin3e582_flow lin3e582_path lin3e617_path lin3e625_resume lin3e626_clock lin3e626_close lin3e91_chain lin3i14_e628_close.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem wide_contact_law n D C g j w s p e b d ds row ss u x c z f :
 let k:=level n in let h:=clockAt D (S j)-1 in let Q:=callDate h in let r:=atDate k Q in
 let q:=contactScale s (child_size (d::ds)) e in
 let rho:=contactDigit s b (d::ds) (row::ss) r in
 let a:=newRows (d::ds) (row::ss) r e in
 7<=k -> rootLimit k Q -> rootCall k h z ->
 routeAt (upperP k) r true e z false f a ->
 callers D (upstairs k) (ageBase k) (List.tl a) C g (S j) w -> w<>[] ->
 shortPath d ds row ss r -> light_rows (d::ds) (row::ss) r ->
 carryData k (20+8*Q+8) (S (S (3+2*Q))) u x ->
 wide_farHit s p e b (d::ds) (row::ss) r u x (freeLeft n (Fb1R (S n)) Q) c ->
 restoredAt n D C g j w s p q rho a c.
Proof.
 intros k h Q r q rho a K L H T J N Short Light Carry Hit.
 pose proof (proj2 (ceiling_count n Q (Nat.le_trans _ _ _ (le_S _ _ (le_n 6)) K) L)) as Room.
 destruct (wide_far_closed n Q s p e b d ds row ss u x c
    (earlier_room n Q _ (Nat.le_succ_diag_r _) Room) Short Light Carry Hit)
   as (R & v & dst & Tail & Band & Run & F).
 destruct (paid_route k h z e f a D C g (S j) w v K L H T J N) as (Rest & Next).
 split;[exact (proj2 (family_clock D j))|].
 exists R,v,dst. refine (conj Tail (conj Band (conj Run (conj F _)))).
 replace (S h) with (clockAt D (S j)) in Rest.
 - exact (conj Rest Next).
 - unfold h. pose proof (caller_clock D (S j)). pose proof (Nat.pow_nonzero 4 (length D) ltac:(lia)). nia.
Qed.
