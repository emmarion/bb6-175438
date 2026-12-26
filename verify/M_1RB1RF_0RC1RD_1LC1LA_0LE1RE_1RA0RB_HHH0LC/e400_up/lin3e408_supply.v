From L3 Require Import lin3e383_test.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e221_loop lin3e25_body lin3e216_room lin3e372_entry lin3e368_opening lin3e377_budget lin3e378_bounds lin3e245_window lin3e246_phase lin3e380_budget lin3e380_return lin3e381_reset lin3e381_resume lin3e381_date lin3e381_next.
Import ListNotations.
From L3 Require Import lin3e384_deficit lin3e382_fund lin3e383_move lin3e382_date lin3e382_refusal lin3e386_fund lin3e407_relay lin3e408_start lin3e408_tests lin3e408_save lin3e408_dv lin3e408_fund lin3e407_stack lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition retained_tag n r lim extra :=
 exists b v, tagged lim (savedBill n+extra) b /\
 entry16 n (seedBalance n) v (smallDv_tag n b r).
Theorem save_to_sixteen_tag n r lim extra :
 1<=n -> branch n=false -> Fin r -> initialTests n -> (0<=extra)%Z ->
 withTests_tag n r lim (savedBill n+extra)%Z -> retained_tag n r lim extra.
Proof.
 intros N0 Br F Test Low (l & R & v & b & src & S0a & Tests & Price & Paid & Rear & Path & State).
 rewrite <-Rear in State.
 unfold tagged in Paid. assert (Cost:(savedBill n<=Z.of_nat b)%Z) by lia.
 destruct (bounded_move (level n) _ _ _ _ _ _ _ _ _ (stoppedOdd _ _) (paidRows n (smallDv_tag n b r)) src
    ltac:(unfold level;lia) Tests (proj1 (full_aligned n (seedBalance n) v (fun j A=>S0a j ltac:(lia)) Price))
    (fun left s m G Cap Hit=>bounded_dv_tag n b r src left s m G Br F Cost Cap Hit) State)
   as (dst & Run & Next).
 exists b,v. split;[exact Paid|].
 exact (date_return n _ v l _ dst N0 Test S0a Price (progress_evstep_trans _ _ _ _ Path Run) Next).
Qed.
Theorem supply_tag n Fb r lim m :
 let ka:=level n in
 1<=n -> branch n=false -> Fin r -> initialTests n -> lifts3 ka 3 ->
 window ka 12 1 2 -> returnSize n+4<=m ->
 firstRelay_tag n Fb r (3*p4 m)%Z lim c0 ->
 retained_tag n r lim (returnReserve n).
Proof.
 intros ka N0 Br F Test L W M R.
 pose proof (power_nonnegative (exitHeight n)).
 pose proof (power_nonnegative (returnSize n)).
 pose proof (power_nonnegative (regularCost ka)).
 refine (save_to_sixteen_tag n r lim _ N0 Br F Test _ (retain_tests_tag n r lim _ N0 Br F Test L _ _)).
 - unfold returnReserve. lia.
 - unfold savedBill,returnReserve. lia.
 - apply save_regular_tag;[exact Br|exact F|exact Test|].
   refine (preserve_credit_tag n Fb r (3*p4 m)%Z lim _ F _ (protect n m Br M) W Test Br R).
   unfold savedBill,returnReserve. fold ka. lia.
Qed.
Theorem supply_at_refusal_tag n tail lim extra :
 let ka:=level n in let irr:=branch n in let e:=exitHeight n in
 1<=n -> branch n=false -> ka<=38 -> initialTests n -> lifts3 ka 3 ->
 retained_tag n tail lim extra -> shortEntry_tag n tail lim extra.
Proof.
 intros ka irr e N Br K Test L (b & v & Paid & E).
 refine (prepare_short_tag n tail lim b extra Br K L _ _).
 - unfold tagged in *. unfold savedBill in Paid. pose proof (power_nonnegative (exitHeight n)). lia.
 - refine (test_gap _ _ _ _ _ _ _ _ _ _).
   + intros y t h (Y & _) _ Cap. exact (below_threshold n y h (regular_below n Br) Y Cap).
   + apply after_placement;[exact N|exact Test|].
     pose proof (next_refusal n _ _ _ N Test E) as Edge.
     refine (next_placement n _ v _ _ _ _ _ N Test L (proj1 (regular_price n))
       (proj2 (regular_price n)) _ Edge).
     intros y r (_ & f & V & _ & B & _).
     exact (Z.le_trans _ _ _ (compare_p4 _ _ (Nat.le_succ_diag_r _)) B).
Qed.
Local Opaque returnReserve firstRelay_tag shortEntry_tag p4 returnSize.
