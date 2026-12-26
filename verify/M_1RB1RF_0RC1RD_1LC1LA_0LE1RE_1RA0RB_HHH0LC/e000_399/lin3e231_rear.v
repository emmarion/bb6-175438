From BusyCoq Require TM.
From L3 Require lin3e197_span.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle.
Import ListNotations.
From L3 Require Import lin3e36_res lin3e20_zone lin3e36_resK lin3e115_entry lin3e216_room lin3e221_blocks lin3e221_place lin3e221_full lin3e221_loop lin3e223_place lin3e223_token lin3e223_cycle lin3e225_contact lin3e224_rear lin3e226_train lin3e226_space lin3e227_relay lin3e227_cycle lin3e227_above lin3e25_body lin3e226_exit lin3e227_start lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma saved_exact n y b r : Fin r ->
 exists Rt, tailAt n b r=den Rt 0inf /\ savedRear y (lin3e197_span.behind (exitSize n) b r) =
    denZ (upperP (level n)) (zStart (level n) y) Rt.
Proof.
 intro R. assert (H:Fin (tailAt n b r)).
 { unfold tailAt,lin3e197_span.behind.
   apply Fin_app. apply Fin_pow. apply Fin_trainR. apply Fin_app.
   apply Fin_pow. apply Fin_app. apply Fin_pow. exact R. }
 destruct H as (Rt & E). exists Rt. split;[exact E|].
 change (savedRear y (lin3e197_span.behind (exitSize n) b r) = denZ (upperP (level n)) [([N.of_nat (y-2)],None,None)] Rt).
 rewrite denZ_cons,trailR_one,Nat2N.id.
 unfold savedRear,tailAt in *. rewrite E. reflexivity.
Qed.
Theorem start_exact n N k i t nn l b y r u x :
 let ka:=level n in let a:=basePair ka k in let j:=nextEight i in let d:=twoExtra t in
 let left:=highLeft (pending ka N k l) (blocks ka (i+6) d) (bigToken u x) in
 i0K ka+3<=2*k -> i+8=2*k+1 -> 2*fourMore k<=N -> fitsK ka nn -> a+10<=nn ->
 gates ka i t -> gates ka j d -> carryData ka i t u x ->
 (p4 (exitSize n)<=Z.of_nat y)%Z -> Fin r ->
 exists Rt mid dst w, tailAt n b r=den Rt 0inf /\
 PairInv n N (S k) (S d) (Placed w) l (denZ (upperP ka) (zStart ka y) Rt) mid /\
 stackExit n left y b r -[tm]->+ mid /\ mid -[tm]->+ dst /\
 Relay n N (fourMore k) i t l (denZ (upperP ka) (zStart ka y) Rt) dst.
Proof.
 intros ka a j d left I L J F A H T C Y R.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (E1:i4K ka a=i+6) by (unfold a,i4K,basePair;lia).
 assert (E2:i6K ka a=j) by (unfold a,i6K,basePair,j,nextEight;lia).
 assert (E3:token_floor ka (i4K ka a) d).
 { apply less_floor.
   pose proof (proj1 (proj2 (proj2 (proj2 H)))) as M.
   replace (i+6) with (i6K ka (a-2)) in M by (unfold a,i6K,basePair;lia).
   pose proof (floor_out ka nn (a-2) d K F ltac:(lia) M) as V.
   replace (i6K ka (a-2)) with (i4K ka a) in V by (unfold i6K,i4K,a,basePair;lia). exact V. }
 pose proof (proj1 (carry_data _ _ _ _ _ K H C)) as U.
 assert (G:3<=y).
 { pose proof (compare_p4 1 (exitSize n) ltac:(unfold exitSize,trainExit;lia)) as P.
   change (4<=p4 (exitSize n))%Z in P. lia. }
 assert (M:gates ka (i6K ka a) d) by (rewrite E2;exact T).
 destruct (reenter_cycle n N k nn d (bigToken u x) y l
   (lin3e197_span.behind (exitSize n) b r) ltac:(fold ka;lia) J F A E3 M U G)
   as (_ & mid & s & m & Inv & D & P & Q).
 fold ka a in Inv,D,P,Q. rewrite E1 in P. rewrite E2 in D,Inv,Q.
 destruct (saved_exact n y b r R) as (Rt & S0a & Z0). fold ka in Z0.
 rewrite Z0 in Inv,Q.
 exists Rt,mid. eexists. exists (lowerGap ka j d (bigToken u x)).
 split;[exact S0a|]. split;[exact Inv|]. split;[exact P|]. split;[exact Q|].
 unfold Relay. cbv zeta. fold ka d j.
 split;[unfold fourMore;lia|]. split;[exact J|]. split;[unfold fourMore;lia|].
 split;[exact H|]. split;[exact T|]. exists u,x,s,m. exact (conj C (conj D eq_refl)).
Qed.
