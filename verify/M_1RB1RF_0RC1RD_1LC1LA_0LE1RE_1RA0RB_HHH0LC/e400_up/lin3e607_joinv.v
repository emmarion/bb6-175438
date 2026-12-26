From BusyCoq Require Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e491_fund lin3c3_marker lin3e137_cnt lin3e203_ret lin3e20_zone lin3e216_room lin3e221_loop lin3e223_place lin3e223_token lin3e359_end lin3e35_kap lin3e360_open lin3e366_join lin3e367_join lin3e370_initial lin3e486_front lin3e490_place lin3e490_post lin3e494_join lin3e213_pair lin3e222_child lin3e222_pair lin3e223_cycle lin3e492_up lin3e494_cycle lin3e494_front lin3e496_join lin3e223_eight lin3e223_lower lin3e223_return lin3e224_rear lin3e496_relay lin3e497_join lin3e224_class lin3e495_res lin3e497_up lin3e92_inv lin3e224_cross lin3e224_merge lin3e498_band lin3e498_merge lin3e498_range lin3e498_window lin3e83_law lin3e92_crossz lin3e607_stack lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition within (lim:Z*Z) f :=
 (Z.of_nat f<=fst lim /\ Z.of_nat f mod 4=snd lim)%Z.
Definition tag_join n Fb R d lim src :=
 let ka:=level n in let z:=depthD ka in
 exists f W s x u v, within lim f /\ let g:=cycleRear ka 12 1 W in
 let y:=upperRemainder ka s g in let a:=newGap ka 20 3 s x in
 let r:=mk6 *> end_train z f R in
 (d-power (next_size (P0K ka))-power z<=Z.of_nat f /\
  2*p4 z<=Z.of_nat W<=120*p4 z)%Z /\
 carryData ka 12 1 s x /\ carryData ka 20 3 u v /\
 (p4 z<=3*Z.of_nat y /\ Z.of_nat y=Z.of_nat (afterChild ka g)-upperCost (upperP ka) s)%Z /\
 (p4 (upperP ka)<=2*Z.of_nat (afterChild ka a))%Z /\
 highBand ka (balanced ka (remT ka 12 3)) /\
 exists rho b, highPaid ka (balanced ka (remT ka 12 3)) rho b /\
 src -[tm]->+ highState ka (from_index (S n) Fb 28) (stripe ka 26 5) (bigToken u v) y r rho b.
Theorem preserve_join n Fb R d lim src :
 6<=level n -> tag_saved (S n) Fb R d lim src -> tag_join n Fb R d lim src.
Proof.
 intros K (y0 & f & (B0 & (Far & Max) & Tag) & Start).
 set (ka:=level n) in *. set (z:=depthD ka) in *.
 fold ka in B0,Far. fold z in B0,Far.
 pose proof (paid_range ka y0 _ K (proj1 (wideD ka)) B0) as Y.
 pose proof (return_room ka y0 (proj1 B0)) as U.
 pose proof (compare_p4 6 (upperP ka) ltac:(unfold upperP,Pnx;lia)) as O.
 change (4096<=p4 (upperP ka))%Z in O.
 set (k:=y0-2). assert (A:y0=k+2) by (unfold k;lia).
 set (W:=lowerGap ka 12 1 (N.of_nat y0)).
 assert (Run:src -[tm]->+ three_paid ka 12 (from_index (S n) Fb 14) W (mk6 *> end_train z f R)).
 { unfold W,z.
 rewrite A in U,Start |- *.
 destruct (place_three ka 10 (from_index (S n) Fb 14) k (end_train (depthD ka) f R)
   K ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & Path).
 assert (J:from_index (S n) Fb 12=two_in ka 10 (from_index (S n) Fb 14)).
 { unfold from_index. replace (cntA (S n) false-12) with (S (S (cntA (S n) false-14)))
   by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia). reflexivity. }
 unfold post_saved in Start. rewrite J in Start. eapply progress_trans;[exact Start|exact Path].
 }
 clear Start U O A. unfold W in Y. fold W in Y. fold z in Y. pose proof Y as Amount. destruct Y as (L & Hi).
 assert (D:S (S (sizeM ka))<=z).
 { pose proof (proj1 (wideD ka)) as V. fold z in V. unfold upperP,Pnx in V.
   unfold sizeM,PEof. lia. }
 set (r:=mk6 *> end_train z f R) in *.
 set (l:=from_index (S n) Fb 20).
 rewrite peel_three in Run.
 destruct (early_cycle ka 12 1 W l r z ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) D L)
   as ((B & E) & (T & A) & rho & m & M & Go).
 destruct (cycle_ascent ka _ rho m _ l (stripe ka 18 3) r ltac:(lia) B M E T)
    as (Sign & s & x & C & Last).
 pose proof (progress_trans _ _ _ _ Go Last) as Step20.
 unfold l,r in Step20.
 rewrite peel_four in Step20,Run.
 destruct (through_relay ka 12 1 s x (cycleRear ka 12 1 W) (from_index (S n) Fb 28)
    (mk6 *> end_train z f R) z K ltac:(lia) ltac:(lia) ltac:(lia) C (proj1 (wideD ka)) A)
  as (Y1 & (L1 & G1) & (H1 & D1) & rho1 & b1 & Pay & Path).
 clear D L T A E M B. rename D1 into D. rename Y1 into Y.
 set (a:=newGap ka 20 3 s x) in *.
 set (r1:=nextRear ka (upperRemainder ka s (cycleRear ka 12 1 W)) (mk6 *> end_train z f R)) in *.
 destruct (second_ascent ka (produced ka 20 3) rho1 b1 a (from_index (S n) Fb 28)
    (stripe ka 26 5) r1 K L1 Pay G1 H1) as (_ & u & v & V & Rise).
 destruct (relay_balance ka 12 1 s x u v K ltac:(lia) C V) as (E & H).
 set (y:=upperRemainder ka s (cycleRear ka 12 1 W)) in *.
 assert (L:4100<=y).
 { pose proof (proj1 (wideD ka)) as J. fold z in J.
   pose proof (compare_p4 7 z ltac:(unfold upperP,Pnx in J;lia)) as F.
   change (16384<=p4 z)%Z in F. clear - Y F. lia. }
 pose proof (early_band ka 12 1 K ltac:(unfold expOK;lia) ltac:(lia)) as B.
 set (h:=ka+extra ka).
 assert (T:2*S h<=P0K ka).
 { unfold h. pose proof (extra_limits ka). pose proof (pK_big ka ltac:(lia)).
   unfold pK in *. lia. }
 specialize (H (S h) T). rewrite p4_eq in H.
 destruct (moving_merge ka (from_index (S n) Fb 28) (stripe ka 26 5) u v a y r h (ka+5)
   (upper_res ka 12 1 (S h)) ltac:(lia) (proj1 V) L (eq_ind_r (highBand ka) B E)
   H (choose_high ka K)) as (rho2 & b & Paid & Step).
 change (12+8) with 20 in E. fold a in E. rewrite E in Paid.
 exists f,W,s,x,u,v. split;[exact (conj Max Tag)|]. split;[exact (conj Far (conj (proj1 Amount) Hi))|]. split;[exact C|]. split;[exact V|].
 split;[exact Y|]. split;[exact D|]. split;[exact B|]. exists rho2,b. split;[exact Paid|].
 eapply progress_trans;[exact Run|]. eapply progress_trans;[exact Step20|]. eapply progress_trans;[exact Path|].
 eapply progress_trans;[exact Rise|exact Step].
Qed.
