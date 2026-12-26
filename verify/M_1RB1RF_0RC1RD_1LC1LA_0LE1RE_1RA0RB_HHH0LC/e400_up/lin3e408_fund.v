From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e223_cycle lin3e223_place lin3e221_loop lin3e137_cnt lin3e20_zone lin3e35_kap lin3e222_child lin3e203_ret lin3e25_body lin3e233_train lin3e366_train lin3e373_return lin3e371_drain lin3e224_cross lin3e372_entry lin3e372_blank lin3e370_initial lin3e368_opening lin3e366_join lin3e359_end lin3e209_supply lin3e222_guard lin3e96_ind lin3e373_fund lin3e373_cost lin3e407_relay lin3e408_train.
Import ListNotations.
From L3 Require Import lin3e407_stack.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition reserved_tag ka r lim (extra:Z) h Rt :=
 let e:=throughD ka (depthD ka) in
 paidRear ka r h Rt /\ tagged lim (extra+power (jumpSize ka e)) h.
Theorem preserve_credit_tag n Fb r d lim extra :
 let ka:=level n in
 Fin r -> (0<=extra)%Z -> jumpBudget ka (d-extra)%Z -> window ka 12 1 2 ->
 initialTests n -> branch n=false -> firstRelay_tag n Fb r d lim c0 ->
 firstStop n (reserved_tag ka r lim extra).
Proof.
 intros ka R Nonneg Budget W Tests Branch (f & y & mid & (((Far & Max) & Tag) & L & U & _) & _ & Run & Relay).
 assert (J:2*fourMore 14<=cntA (S n) false).
 { pose proof (kL_ge (S n));unfold cntA,fourMore;destruct (Nat.even (S n));lia. }
 assert (Short:smallTrain ka (depthD ka) y f).
 { pose proof (wideD ka) as (Z0 & B). unfold smallTrain. split.
   - unfold upperP,Pnx,PK in Z0. lia.
   - split;[unfold qHigh,depthD,sizeD,z3,above,spanD,next_size,end_size,tsize,upperP,Pnx,childWidth,PK;lia|]. split;[exact L|]. split;[exact U|].
     unfold jumpBudget in Budget. fold ka in Far.
     pose proof (Z.pow_nonneg 4 (Z.of_nat (jumpSize ka (throughD ka (depthD ka))+3)) ltac:(lia)).
     unfold power in *. lia. }
 destruct (priced_train_tag _ _ _ _ _ _ _ _ _ _ _ R Short W J Relay)
   as (v & h & Rt & dst & Cost & Stored & Move & H).
 destruct Cost as (V & Left & Same).
 assert (Scale:atSize n=throughD ka (depthD ka)) by (unfold atSize;rewrite Branch;reflexivity).
 refine (from_entry n (Lres (S n) Fb) v h Rt dst _ Tests _ _ (progress_trans _ _ _ _ Run Move) _).
 - rewrite Scale. exact (lower_price _ _ V).
 - unfold reserved_tag,paidRear,tagged. cbv zeta. split;[split;[exact Stored|]|];
     unfold jumpBudget in Budget; fold ka in Far; clear - Far Left Budget Nonneg Max Same Tag;
     unfold ka in *; cbv zeta in *; pose proof (Z.pow_nonneg 4 (Z.of_nat (jumpSize (level n) (throughD (level n) (depthD (level n)))+3)) ltac:(lia)); unfold power in *; lia.
 - unfold atRow,atPair,atIndex,atWait. rewrite Branch. exact (H 0 0 0 []).
Qed.
