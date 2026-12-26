From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e223_cycle lin3e255_clock lin3e221_loop lin3e255_run lin3e137_cnt lin3e368_origin lin3e25_body lin3e372_entry lin3e368_opening lin3e374_dates lin3e257_budget lin3e377_budget lin3e377_date lin3e256_join lin3e243_affine lin3e243_range lin3e378_visit lin3e378_bounds lin3e245_window lin3e246_phase lin3e246_stop lin3e380_budget lin3e380_return lin3e381_forms lin3e381_reset lin3e381_resume lin3e381_guards lin3e381_date lin3e383_move lin3e386_fund lin3e407_relay lin3e408_dv lin3e407_stack lin3e96_ind.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e227_relay lin3e228_loop lin3e228_two lin3e236_turns lin3e236_push lin3e93_sweep lin3e454_base.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque bottomSix.
Definition at_entry16 n r v (P:nat -> side -> Prop) :=
 let ka:=level n in let irr:=branch n in
 exists y tail R rs w dst,
 let st:=rowAgain ka r v y in
 P y tail /\ tailRows irr tail=den R 0inf /\
 series3 ka r 14 /\ length rs=14 /\ length (rsOf st)=2 /\ digit st=0 /\
 c0 -[tm]->+ dst /\
 paired n irr (pairsB irr 8 16) (indexB irr 8 16) (waitB irr 8 16) bottomSix R rs w (shift3 ka 5 r) st dst /\
 DatedBoth n irr bottomSix R (specs ka 3) 8 twoMode 16 (brief st) dst.
Theorem at_date_return n r v P src :
 let ka:=level n in let irr:=branch n in
 let k:=pairsB irr 8 0 in let i:=indexB irr 8 0 in let t:=waitB irr 8 0 in
 let left:=restAt ka irr (cntA (S n) irr) (k+60) bottomSix in
 1<=n -> initialTests n -> series3 ka r 14 -> (p4 (shape n)<=Z.of_nat v)%Z ->
 c0 -[tm]->+ src ->
 FourthState ka 0 0 (i+96) (t+24) 12 left r v 3 (paidRows n P src) ->
 at_entry16 n r v P.
Proof.
 intros ka irr k i t left N Test F Price H State.
 destruct (return_guards n N Test) as (_ & Count & _ & W & I0).
 fold ka irr k in Count,W,I0.
 assert (J:2*fourMore (k+60)<=cntA (S n) irr) by (unfold fourMore;lia).
 assert (Id:relayIndex irr (k+60) (thrice nextEight (i+96))) by
   (unfold i,k;destruct irr;reflexivity).
 assert (U:window ka (thrice nextEight (i+96)) (thrice twoExtra (t+24)) 2).
 { replace (thrice nextEight (i+96)) with (i+8*15) by (unfold thrice,twice,nextEight;lia).
   replace (thrice twoExtra (t+24)) with (t+2*15) by (unfold thrice,twice,twoExtra;lia).
   exact (window_tail ka i t 2 15 (window_shrink _ _ _ _ 17 W ltac:(lia) ltac:(lia)) (le_n _)). }
 destruct (resume_rows n irr (k+60) (i+96) (t+24) 12 bottomSix r v P src I0 Id J U
   (fun j A=>F j ltac:(lia)) Price State)
   as (y & tail & R & rs & w & dst & Pay & Rear & Len & Size & D & Step & Pair).
 assert (K1:fourMore (k+60)=pairsB irr 8 16) by (unfold k;destruct irr;reflexivity).
 assert (I1:fourth nextEight (i+96)=indexB irr 8 16) by (unfold i;destruct irr;reflexivity).
 assert (T1:fourth twoExtra (t+24)=waitB irr 8 16) by (unfold t;destruct irr;reflexivity).
 rewrite K1,I1,T1 in Pair.
 exists y,tail,R. exists rs,w,dst.
 split;[exact Pay|]. split;[exact Rear|]. split;[exact F|]. split;[exact Len|].
 split;[exact Size|]. split;[exact D|]. split;[exact (progress_trans _ _ _ _ H Step)|].
 exact (conj Pair (redated _ _ _ _ _ _ _ _ _ _ Len Size Pair)).
Qed.
Definition at_retained_tag n r lim extra :=
 exists b v, tagged lim (savedBill n+extra) b /\
 at_entry16 n (seedBalance n) v (smallDv_tag n b r).
Theorem at_save_to_sixteen_tag n r lim extra :
 1<=n -> branch n=false -> Fin r -> initialTests n -> (0<=extra)%Z ->
 at_withTests_tag n r lim (savedBill n+extra)%Z -> at_retained_tag n r lim extra.
Proof.
 intros N0 Br F Test Low (R & v & b & src & S0a & Tests & Price & Paid & Rear & Path & State).
 rewrite <-Rear in State.
 unfold tagged in Paid. assert (Cost:(savedBill n<=Z.of_nat b)%Z) by lia.
 destruct (bounded_move (level n) _ _ _ _ _ _ _ _ _ (stoppedOdd _ _) (paidRows n (smallDv_tag n b r)) src
    ltac:(unfold level;lia) Tests (proj1 (full_aligned n (seedBalance n) v (fun j A=>S0a j ltac:(lia)) Price))
    (fun left s m G Cap Hit=>bounded_dv_tag n b r src left s m G Br F Cost Cap Hit) State)
   as (dst & Run & Next).
 exists b,v. split;[exact Paid|].
 exact (at_date_return n _ v _ dst N0 Test S0a Price (progress_evstep_trans _ _ _ _ Path Run) Next).
Qed.
Theorem at_supply_tag n Fb r lim m :
 let ka:=level n in
 Lres (S n) Fb=bottomSix ->
 1<=n -> branch n=false -> Fin r -> initialTests n -> lifts3 ka 3 ->
 window ka 12 1 2 -> returnSize n+4<=m ->
 firstRelay_tag n Fb r (3*p4 m)%Z lim c0 ->
 at_retained_tag n r lim (returnReserve n).
Proof.
 intros ka LeftEq N0 Br F Test L W M R.
 pose proof (power_nonnegative (exitHeight n)).
 pose proof (power_nonnegative (returnSize n)).
 pose proof (power_nonnegative (regularCost ka)).
 refine (at_save_to_sixteen_tag n r lim _ N0 Br F Test _ (at_retain_tests_tag n r lim _ N0 Br F Test L _ _)).
 - clear LeftEq. unfold returnReserve. lia.
 - clear LeftEq. unfold savedBill,returnReserve. lia.
 - apply at_save_regular_tag;[exact Br|exact F|exact Test|].
   refine (at_preserve_credit_tag n Fb r (3*p4 m)%Z lim _ LeftEq F _ (protect n m Br M) W Test Br R).
   clear LeftEq. unfold savedBill,returnReserve. fold ka. lia.
Qed.
