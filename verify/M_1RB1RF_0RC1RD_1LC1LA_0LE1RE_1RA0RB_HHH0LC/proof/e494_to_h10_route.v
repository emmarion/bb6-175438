(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require lin3e516_digit.
From L3 Require Import e21_to_e196_balance e89_to_e493_accept e35_to_e702_origin d0_to_e18_cycle e137_to_e293_walk e210_to_e690_price
 e221_to_e308_gate e227_to_e373_lift e33_to_e509_amount e37_to_e127_toti e74_to_e96_ind e89_to_e701_range e9_to_e16_pi r2_to_r6_sym.
Unset Lia Cache. Unset Nia Cache.

Module lin3e494_cycle.
Import lin3e213_pair lin3e221_cross lin3e369_cycle lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* t counts earlier tokens on the stripe. At t=0 this is the opening. *)
Theorem early_cycle ka i t W l r z :
 3<=ka -> 2*(2+t)<=i -> i+6<=12*ka -> 5*(2+t)<=2*(i+2)+1 ->
 S (S (sizeM ka))<=z -> (2*p4 z<=Z.of_nat W)%Z ->
 placed_ascent ka i t W l r z.
Proof.
 intros H I J B U V.
 apply three_pairs;[exact H|apply merge_full,early_merge;lia| |apply merge_full,early_merge;lia|exact U|exact V].
 exact (proj1 (early_merge ka (i+4) t H ltac:(lia) ltac:(lia))).
Qed.
End lin3e494_cycle.

Module lin3e497_balance.
Import lin3e92_inv lin3e9_unit lin3e222_child lin3e223_place lin3e223_eight lin3e224_rear lin3e224_class lin3e480_prices lin3e134_tok lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma direct_token ka i t s m :
 (3<=ka)%nat -> (2*(2+t)+5<=i /\ i+6<=12*ka)%nat -> carryData ka i t s m ->
 3*p4 (upperP ka)<=Z.of_N (bigToken s m).
Proof.
 intros K0 H C. assert (K:(3<=ka)%nat) by lia.
 assert (E:expOK i (2+t)) by (unfold expOK;lia).
 refine (token_at ka i t s m K E _ C).
 exact (proj2 (linear_price ka (i+6) (2+S (S t)) K0 ltac:(lia) ltac:(lia) ltac:(unfold expZ;lia))).
Qed.
Theorem relay_balance ka i t s x u v f :
 (3<=ka)%nat -> (2*(2+t)+5<=i /\ i+14<=12*ka)%nat ->
 carryData ka i t s x -> settledAt ka (i+8) (S (S t)) u v f ->
 let g:=newGap ka (i+8) (S (S t)) s x in
 Z.of_nat (afterChild ka g f)-Z.of_N (bOf (above ka) u)=balanced ka (remT ka i (2+t)).
Proof.
 intros K H A C g.
 pose proof (proj2 (linear_price ka (i+8+2) (2+S (S (S t))) K ltac:(lia) ltac:(lia) ltac:(unfold expZ;lia))) as M.
 exact (balance_at ka i t s x u v f ltac:(lia) ltac:(unfold expOK;lia) (lin3e220_merge.band_wide _ _ _ M)
   (direct_token ka i t s x K ltac:(lia) A) A C).
Qed.
End lin3e497_balance.

Module lin3h05_origin.
Import lin3e96_ind lin3e137_cnt lin3e223_place lin3e20_zone lin3e223_cycle lin3e224_margin lin3e227_relay lin3e368_origin lin3e221_blocks
 lin3e222_child lin3e223_eight lin3e224_rear lin3e451_pairs.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* The dates are those of the root's entry in the table. The opening has
   the date 1. At date 0 the rear itself stands in front of the root (lin3i26_late.date_zero). *)
Definition pairsO (o:bool) Q := 14-2*origin o+4*Q.
Definition indexO (o:bool) Q := 12-3*origin o+8*Q.
Definition countO (o:bool) Q := 1-origin o+2*Q.
Definition first_dateO (o:bool) ka := (2*origin o+(ka-4))/8.
Definition atDateO o ka Q := balanceAt ka (indexO o Q) (countO o Q).
Definition roomAtO o m Q := margin (S m+2) (indexO o Q+8*2) (countO o Q+2*2).
Lemma room_list o m Q : roomAtO o m Q -> 2*pairsO o (S Q)<cntA m o.
Proof.
 intro H. pose proof (list_length o m) as E. cbv zeta in E.
 unfold roomAtO,margin,lin3e221_next.smallIndex,indexO,countO,pairsO in *. destruct o;cbn [origin] in *;destruct (Nat.even m);lia.
Qed.
(* A free ascent always joins two consecutive carries. At and beyond
   the first date the first group of four merges is paid. The last merge
   of the second group need only be full: the root that has just passed
   its last turn stands in a free state too. *)
Definition freeAtO o m R Q z c :=
 let ka:=S m+2 in let k:=pairsO o Q in let i:=indexO o Q in let t:=countO o Q in
 let j:=nextEight i in let d:=twoExtra t in
 2*k<=cntA m o /\
 (first_dateO o ka<=Q -> gates ka i t /\ fullGates ka j d) /\
 exists s x u v f, carryData ka i t s x /\ settledAt ka j d u v f /\
 c=ascent ka (leftFrom ka (firstIndex o k) (Lres m)) (blocks ka (j+6) (twoExtra d))
    u v (newGap ka j d s x) f (denZ (upperP ka) z R).
Lemma index_line o Q : relayIndex o (pairsO o Q) (indexO o Q).
Proof. unfold relayIndex,firstIndex,pairsO,indexO. destruct o;cbn [origin];lia. Qed.
Lemma next_date o Q :
 indexO o (S Q)=nextEight (indexO o Q) /\ countO o (S Q)=twoExtra (countO o Q).
Proof. unfold indexO,countO,nextEight,twoExtra. destruct o;cbn [origin];lia. Qed.
Lemma correct_dateO o ka Q : first_dateO o ka<=Q <-> ka+2*origin o<=11+8*Q.
Proof.
 unfold first_dateO. pose proof (Nat.div_mod (2*origin o+(ka-4)) 8 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (2*origin o+(ka-4)) 8 ltac:(lia)). destruct o;cbn [origin] in *;lia.
Qed.
Lemma current_rangeO o ka Q : first_dateO o ka<=Q -> lin3e92_crossz.valOK ka (indexO o Q) (2+countO o Q).
Proof. rewrite correct_dateO. unfold lin3e92_crossz.valOK,lin3e35_wok.hK,indexO,countO. destruct o,(Nat.odd ka);cbn [origin];lia. Qed.
Lemma next_gates o m R Q z c : first_dateO o (S m+2)<=Q ->
 freeAtO o m R Q z c -> fullGates (S m+2) (indexO o Q+8) (S (S (countO o Q))).
Proof. intros L (_ & G & _). exact (proj2 (G L)). Qed.
End lin3h05_origin.

Module lin3h15_base.
Import lin3e368_origin.
Local Open Scope nat_scope.
Class Line := irr : bool.
Section Line.
Context {L : Line}.
Definition lineOg : nat := origin irr.
Lemma origin_range : lineOg<=1 /\ origin irr=lineOg.
Proof. unfold lineOg,origin. destruct irr; split; (lia||reflexivity). Qed.
End Line.
End lin3h15_base.

Module lin3e499_align.
Import lin3e92_inv lin3e227_relay lin3e228_capacity lin3e38_k2 lin3e27_geo lin3e224_class.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem row_value ka i t :
 3<=ka -> expOK i (2+t) ->
 balanceAt ka (i+8) (S (S t))=(lam2*balanceAt ka i t+kap2K ka)%Z.
Proof.
 intros K E. unfold balanceAt. rewrite (cycle_shift ka i t ltac:(lia) E). apply affine_next.
Qed.
End lin3e499_align.
