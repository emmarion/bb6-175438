(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From L3 Require lin3e516_digit.
From BusyCoq Require TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d25_to_s5_absorb e112_to_e216_room e115_to_e211_gate e121_to_e202_path e12_to_e12_place e137_to_e293_walk
 e15_to_e17_bval e197_to_e356_size e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e227_to_e373_lift e26_to_e34_link e33_to_e509_amount
 e35_to_e702_origin e360_to_e496_extra e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e508_to_e510_size e74_to_e96_ind e83_to_e105_model
 e89_to_e493_accept e89_to_e701_range e9_to_e16_pi r2_to_r6_sym.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e502_date.
Import Individual62.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition first_date ka := (ka-12)/8.
Lemma correct_date ka Q : first_date ka<=Q <-> ka<=19+8*Q.
Proof.
 unfold first_date. pose proof (Nat.div_mod (ka-12) 8 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (ka-12) 8 ltac:(lia)). lia.
Qed.
End lin3e502_date.

Module lin3e494_cycle.
Import lin3e35_cst lin3r_rules lin3e213_pair lin3e92_inv lin3e220_merge lin3e220_choice lin3e221_place lin3e494_front lin3e486_front
 lin3e221_cross lin3e369_cycle lin3e222_guard lin3e222_child lin3e222_pair lin3e222_five lin3e38_cyc lin3e223_cycle lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* t counts earlier tokens on the stripe. At t=0 this is the opening. *)
Theorem early_cycle ka i t W l r z :
 4<=ka -> 2*(2+t)<=i -> i+6<=12*ka -> 5*(2+t)<=2*(i+2)+1 ->
 S (S (sizeM ka))<=z -> (2*p4 z<=Z.of_nat W)%Z ->
 let g:=residueM ka (i+2) (2+t) W in let w:=gapAfter ka (i+4) t (countM ka (i+2) (2+t)) in
 let L:=two_in ka i (two_in ka (i+2) (two_in ka (i+4) l)) in
 (4100<=w /\ Z.of_nat w=cycleGap ka i (1+t)) /\
 (ccUK ka<=Z.of_nat g /\ p4 z<=2*Z.of_nat (afterChild ka g))%Z /\
 exists rho m, paidM ka (i+6) (2+S t) rho m /\
 placed ka i t L W r -[tm]->+
 mergedM ka l (stripe ka (i+6) (S t)) w (olderGap ka g r) rho m.
Proof.
 intros H I J B U V.
 apply three_pairs;[exact H|apply early_merge;lia| |apply early_merge;lia|exact U|exact V].
 exact (proj1 (early_merge ka (i+4) t H ltac:(lia) ltac:(lia))).
Qed.
End lin3e494_cycle.

Module lin3e497_balance.
Import lin3e92_inv lin3e9_unit lin3e38_l1c lin3e38_cyc lin3e222_child lin3e223_place lin3e223_token lin3e223_cycle lin3e223_eight lin3e224_balance
 lin3e224_rear lin3e224_class lin3e222_pair lin3e480_prices lin3e492_band lin3e494_cycle lin3e134_tok lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma direct_token ka i t s m :
 (4<=ka)%nat -> (2*(2+t)+5<=i /\ i+6<=12*ka)%nat -> carryData ka i t s m ->
 3*p4 (upperP ka)<=Z.of_N (bigToken s m).
Proof.
 intros K0 H C. assert (K:(3<=ka)%nat) by lia.
 assert (E:expOK i (2+t)) by (unfold expOK;lia).
 destruct (cycle_bounds ka i (2+t) _ K0 ltac:(lia) E ltac:(lia) (cycle_exact ka i t K E)) as (_ & O).
 exact (upper_from_bound _ _ _ _ _ _ K O C).
Qed.
Theorem relay_balance ka i t s x u v :
 (4<=ka)%nat -> (2*(2+t)+5<=i /\ i+14<=12*ka)%nat ->
 carryData ka i t s x -> carryData ka (i+8) (S (S t)) u v ->
 let g:=newGap ka (i+8) (S (S t)) s x in
 Z.of_nat (afterChild ka g)-Z.of_N (bOf (above ka) u)=balanced ka (remT ka i (2+t)).
Proof.
 intros K H A C g.
 pose proof (proj2 (linear_price ka (i+8+2) (2+S (S (S t))) K ltac:(lia) ltac:(lia) ltac:(unfold expZ;lia))) as M.
 exact (balance_at ka i t s x u v ltac:(lia) ltac:(unfold expOK;lia) M
   (direct_token ka i t s x K ltac:(lia) A) A C).
Qed.
End lin3e497_balance.

Module lin3h05_origin.
Import lin3e96_ind lin3e137_cnt lin3e223_place lin3r_rules lin3e20_zone lin3e221_loop lin3e223_cycle lin3e224_class lin3e224_margin lin3e227_relay
 lin3e368_origin lin3e221_blocks lin3e222_child lin3e223_eight lin3e224_rear.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition pairsO (o:bool) Q := 18-2*origin o+4*Q.
Definition indexO (o:bool) Q := 20-3*origin o+8*Q.
Definition countO (o:bool) Q := 3-origin o+2*Q.
Definition first_dateO (o:bool) ka := (2*origin o+(ka-12))/8.
Definition atDateO o ka Q := balanceAt ka (indexO o Q) (countO o Q).
Definition roomAtO o n Q :=
 2*pairsO o (S Q)<=cntA (S n) o /\
 margin (level n) (indexO o Q+8*2) (countO o Q+2*2).
(* A free ascent always joins two consecutive carries. At and beyond
   the first date both groups of four merges satisfy the ordinary gates. *)
Definition freeAtO o n R Q z c :=
 let ka:=level n in let k:=pairsO o Q in let i:=indexO o Q in let t:=countO o Q in
 let j:=nextEight i in let d:=twoExtra t in
 2*k<=cntA (S n) o /\
 (first_dateO o ka<=Q -> gates ka i t /\ gates ka j d) /\
 exists s m u x, carryData ka i t s m /\ carryData ka j d u x /\
 c=ascent ka (restAt ka o (cntA (S n) o) k (Lres (S n))) (blocks ka (j+6) (twoExtra d))
    u x (newGap ka j d s m) (denZ (upperP ka) z R).
Definition freeAt := freeAtO false.
Lemma index_regular Q : indexO false Q=20+8*Q. Proof. reflexivity. Qed.
Lemma count_regular Q : countO false Q=3+2*Q. Proof. reflexivity. Qed.
Lemma index_line o Q : relayIndex o (pairsO o Q) (indexO o Q).
Proof. unfold relayIndex,firstIndex,pairsO,indexO. destruct o;cbn [origin];lia. Qed.
Lemma next_date o Q :
 pairsO o (S Q)=fourMore (pairsO o Q) /\ indexO o (S Q)=nextEight (indexO o Q) /\
 countO o (S Q)=twoExtra (countO o Q).
Proof. unfold pairsO,indexO,countO,fourMore,nextEight,twoExtra. destruct o;cbn [origin];lia. Qed.
Lemma correct_dateO o ka Q : first_dateO o ka<=Q <-> ka+2*origin o<=19+8*Q.
Proof.
 unfold first_dateO. pose proof (Nat.div_mod (2*origin o+(ka-12)) 8 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (2*origin o+(ka-12)) 8 ltac:(lia)). destruct o;cbn [origin] in *;lia.
Qed.
Lemma current_rangeO o ka Q : first_dateO o ka<=Q -> largeExp ka (indexO o Q) (countO o Q).
Proof. rewrite correct_dateO. unfold largeExp,indexO,countO. destruct o;cbn [origin];lia. Qed.
Lemma next_gates o n R Q z c : first_dateO o (level n)<=Q ->
 freeAtO o n R Q z c -> gates (level n) (indexO o Q+8) (S (S (countO o Q))).
Proof. intros L (_ & G & _). exact (proj2 (G L)). Qed.
End lin3h05_origin.

Module lin3h15_base.
Import lin3e9_inv lin3e38_k2 lin3e227_relay lin3e224_class lin3e83_law lin3e92_inv lin3e92_crossz lin3e368_origin lin3h05_origin.
Local Open Scope nat_scope.
Class Line := irr : bool.
Section Line.
Context {L : Line}.
Definition lineOg : nat := origin irr.
Lemma origin_range : lineOg<=1 /\ origin irr=lineOg.
Proof. unfold lineOg,origin. destruct irr; split; (lia||reflexivity). Qed.
End Line.
Section Class.
Context {L : Line}.
Definition first_date ka := first_dateO irr ka.
Lemma correct_date ka Q : first_date ka<=Q <-> ka+2*lineOg<=19+8*Q.
Proof. apply correct_dateO. Qed.
(* At and after first_date the power in Yq already fills the window. *)
Theorem class_date ka Q : 4<=ka -> first_date ka<=Q ->
 (atDateO irr ka Q mod mZ (ka+5)=c2K ka)%Z.
Proof.
 intros K H. pose proof (current_rangeO irr ka Q H) as E. unfold largeExp in E.
 unfold atDateO,balanceAt. apply (proj1 (lin3e516_digit.root_class ka _ ltac:(lia))).
 rewrite factor_balance,(vv_tok ka ltac:(lia)) by (unfold expOK;lia).
 apply Z.divide_mul_r. apply Z.divide_mul_l. apply Z.divide_mul_r.
 unfold Yq. rewrite p2_pow. apply Z.divide_mul_r. apply mZ_div2. lia.
Qed.
End Class.
End lin3h15_base.

Module lin3e499_align.
Import lin3e92_inv lin3e227_relay lin3e228_capacity lin3e38_k2 lin3e27_geo lin3e224_class.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem row_value ka i t :
 4<=ka -> expOK i (2+t) ->
 balanceAt ka (i+8) (S (S t))=(lam2*balanceAt ka i t+kap2K ka)%Z.
Proof.
 intros K E. unfold balanceAt. rewrite (cycle_shift ka i t ltac:(lia) E). apply affine_next.
Qed.
End lin3e499_align.

Module lin3h16_e511_scale.
Import lin3e27_geo lin3e508_dist lin3e508_size lin3e510_size lin3e93_sweep lin3h15_base.
Local Open Scope Z_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Definition spanT d := (20-2*lineOg+8*d)%nat.
Definition weight d j := 273537564925*muL lam2^Z.of_nat j * factorY (10-lineOg+4*d) (5-lineOg+2*d).
Lemma weight_size d j : (j<=S d)%nat -> weighted (spanT d) (widthR (spanT d)) (weight d j).
Proof.
 intro J. pose proof origin_range as OR_.
 set (m:=(10-lineOg+4*d)%nat). set (i:=(5-lineOg+2*d)%nat).
 pose proof (initial_weight m i (spanT d) (2*m+5*i+28) ltac:(unfold m,i,spanT;lia)) as W.
 unfold weight. rewrite Z.mul_comm with (n:=273537564925),<-Z.mul_assoc.
 apply (weight_pow _ _ 19 _ _ _ _ W);[unfold muL,lam2;change (p4 19) with 274877906944;lia|].
 unfold m,i,spanT,widthR;lia.
Qed.
End Line.
End lin3h16_e511_scale.

Module lin3e496_place.
Import lin3e35_cst lin3r_rules lin3k_phi lin3e35_kap lin3e212_merge lin3e83_law lin3e494_front lin3e486_front lin3e227_place lin3e221_cross lin3e92_inv lin3e13_turn lin3r_round lin3e223_lower
 lin3e223_place lin3e223_token lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem place_token ka a t X y l r :
 4<=ka -> 2*(2+t)+5<=a+2<=12*ka -> 2+t<=9 ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 let i:=a+2 in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 upperWalk ka (two_in ka a l) (stripe ka a t) X y r -[tm]->+
 placed ka i (S t) l w (nextRear ka y r).
Proof.
 intros H I J A i w.
 set (q:=upperP ka) in *. set (R:=trainS q (N.of_nat y) r).
 assert (X0:(4098<=X)%N) by exact (proj1 (lower_room ka i t X ltac:(lia) ltac:(unfold expOK;lia) A)).
 destruct (place_under ka a t X l (nextRear ka y r) [2;N.to_nat X]
   (repeat Tp (S (6*Lp q))) R H (proj1 (early_merge ka (a+2) t H ltac:(lia) ltac:(lia))) A ltac:(repeat constructor;lia) eq_refl
   ltac:(rewrite lin3s3_ret.returned_fw,rs_tl0_rep,N2Nat.inj_sub;reflexivity)) as (W & Run).
 split;[exact W|]. unfold upperWalk. fold q R.
 rewrite (walkS_chr _ _ (N.of_nat (6*Lp q+2)) _ (6*Lp q) ltac:(lia)). exact Run.
Qed.
End lin3e496_place.

Module lin3e496_relay.
Import lin3r_rules lin3e20_zone lin3e213_pair lin3e92_inv lin3e220_merge lin3e494_front lin3e486_front lin3e222_guard lin3e222_child lin3e222_pair lin3e38_cyc
 lin3e223_lower lin3e223_place lin3e223_token lin3e223_return lin3e223_eight lin3e492_band lin3e496_place lin3e494_cycle lin3e224_rear lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition four_pairs ka i l :=
 let j:=i+8 in two_in ka (i+6) (two_in ka j (two_in ka (j+2) (two_in ka (j+4) l))).
Theorem through_relay ka i t s m g l r z :
 4<=ka -> 2*(2+t)+5<=i -> i+14<=12*ka -> 2+t+4<=9 ->
 carryData ka i t s m ->
 upperP ka+5<=z -> (p4 z<=2*Z.of_nat (afterChild ka g))%Z ->
 let j:=i+8 in let d:=S (S t) in let w:=produced ka j d in
 let y:=upperRemainder ka s g in let R:=nextRear ka y r in let f:=newGap ka j d s m in
 (p4 z<=3*Z.of_nat y /\ Z.of_nat y=Z.of_nat (afterChild ka g)-upperCost (upperP ka) s)%Z /\
 (4100<=w /\ Z.of_nat w=cycleGap ka j (2+d)) /\
 (ccUK ka<=Z.of_nat f /\ p4 (upperP ka)<=2*Z.of_nat (afterChild ka f))%Z /\
 exists rho b, paidM ka (j+6) (S (S (2+d))) rho b /\
 ascent ka (four_pairs ka i l) (stripe ka (i+6) d) s m g r -[tm]->+
 mergedM ka l (stripe ka (j+6) (S (S d))) w (olderGap ka f R) rho b.
Proof.
 intros H I J B C D Paid j d w y R f. assert (K:3<=ka) by lia.
 pose proof (lin3e497_balance.direct_token ka i t s m H ltac:(lia) C) as T.
 destruct (place_upper ka (four_pairs ka i l) (stripe ka (i+6) d) s m g r z
    K (proj1 C) D Paid) as (A & P & Q).
 fold (upperRemainder ka s g) in A,P,Q. fold y in A,P,Q.
 set (L:=two_in ka j (two_in ka (j+2) (two_in ka (j+4) l))).
 destruct (place_token ka (i+6) d (bigToken s m) y L r H
    ltac:(unfold d;lia) ltac:(unfold d;lia) T) as (G & Place).
 replace (i+6+2) with j in G,Place by (unfold j;lia).
 assert (F:S (S (sizeM ka))<=upperP ka).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 destruct (early_cycle ka j (S d) (upperReturn ka j d s m) l R (upperP ka)
   H ltac:(unfold j,d;lia) ltac:(unfold j;lia) ltac:(unfold d;lia) F G)
    as (X & Y & rho & b & Cost & Go).
 split;[exact (conj A P)|]. split;[exact X|]. split;[exact Y|].
 exists rho,b. split;[exact Cost|].
 eapply progress_trans;[exact Q|]. eapply progress_trans;[exact Place|exact Go].
Qed.
End lin3e496_relay.

Module lin3e511_scale.
Local Open Scope nat_scope.
Notation spanT := (@lin3h16_e511_scale.spanT false).
Notation weight := (@lin3h16_e511_scale.weight false).
Notation weight_size := (@lin3h16_e511_scale.weight_size false).
End lin3e511_scale.

Module lin3h10_route.
Import Individual62 lin3e227_relay.
Local Open Scope nat_scope.
Notation lineT ka J := (balanceAt ka (17+8*J) (2+2*J)) (only parsing).
End lin3h10_route.
