From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e36_res lin3e212_short lin3e36_resK lin3e115_entry lin3e212_place lin3e218_pair lin3e218_return lin3e219_cost lin3e219_place lin3e219_path lin3e220_front lin3e220_choice lin3e220_path lin3e221_place lin3e221_full lin3e221_partial lin3e221_loop lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition realGap n a v g :=
 gapAfter (level n) (i8K (level n) a) 0 (returnCount n a v g).
Lemma real_gap_exact n a v rho k g :
 shortfall (level n) a v rho k ->
 realGap n a v g=after8 n a v rho k g.
Proof.
 intro H. unfold realGap,after8. rewrite (return_exact _ _ _ _ _ g H).
 unfold gapAfter,expense,cost8,fixedCost,level. cbv zeta.
 replace (2+0) with 2 by lia. f_equal. ring.
Qed.
Theorem actual_carry n nn a v g h :
 let ka:=level n in let i:=i10K ka a in let w:=realGap n a v g in
 ready_pair n nn a v g h ->
 (2*p4 (depth n)<=Z.of_nat w)%Z /\ mergeOK ka i 1 /\ overOK ka i 1 w /\
 (p4 (depth n)<=Z.of_nat (residueM ka i 3 w))%Z.
Proof.
 intros ka i w (F & J & G & V & _).
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (short_start ka nn a v 0inf 0inf K F J G V) as (rho & k & H & _).
 destruct (entry8 ka a K G) as (_ & _ & _ & A).
 destruct (room8 n a v rho k g H A) as (_ & _ & W).
 rewrite <- (real_gap_exact _ _ _ _ _ _ H) in W. fold w in W.
 destruct (entry10 ka a G) as (_ & T).
 destruct (prepare3 ka i K T) as (_ & _ & D).
 destruct T as (U & C & B).
 assert (M:mergeOK ka i 1) by exact (conj (conj D C) (conj U B)).
 exact (conj W (conj M (ample_guard ka i 1 w _ K M (deeper n) W))).
Qed.
Lemma move_place n k nn a m :
 let ka:=level n in
 i0K ka+1<=2*k -> basePair ka k=a -> fitsK ka nn -> a+6<=nn ->
 EntryOKb ka a=true ->
 PairMove n (S k) 0 (Returned m) sameR 1
    (Placed (gapAfter ka (i8K ka a) 0 m)) sameR.
Proof.
 intros ka I A F J G.
 destruct (entry8 ka a ltac:(unfold ka,level;lia) G) as (_ & V & C & _).
 assert (E:basePair ka (S k)=a+2) by (rewrite (proj1 (base_next _ _ I)),A;reflexivity).
 assert (U:i6K ka (basePair ka (S k))=i8K ka a) by (unfold i6K,i8K;lia).
 rewrite <-U. apply (PlaceMove n (S k) nn 0 m);[exact F|fold ka;lia|].
 fold ka. rewrite U. exact (conj V C).
Qed.
Lemma move_full n k nn a w :
 let ka:=level n in let i:=i10K ka a in
 i0K ka+1<=2*k -> basePair ka k=a -> fitsK ka nn -> a+8<=nn ->
 mergeOK ka i 1 -> overOK ka i 1 w ->
 PairMove n (S (S k)) 1 (Placed w) sameR 1
   (Returned (countM ka i 3)) (frozenM ka i 1 w).
Proof.
 intros ka i I A F J G O.
 assert (E:basePair ka (S (S k))=a+4) by (unfold basePair in *;lia).
 assert (U:i6K ka (basePair ka (S (S k)))=i) by (unfold i6K,i,i10K;lia).
 rewrite <-U. apply (FullMove n (S (S k)) nn 1 w);fold ka;[exact F|lia|rewrite U;exact G|rewrite U;exact O].
Qed.
Theorem first_moves n k nn nn' a v g h :
 let ka:=level n in let i:=i10K ka a in let w:=realGap n a v g in
 i0K ka+1<=2*k -> basePair ka k=a ->
 ready_pair n nn a v g h -> fitsK ka nn' -> a+8<=nn' ->
 PairMove n k 0 (Placed (tailgap ka a v)) (rearTrains n g h)
      0 (Returned (returnCount n a v g)) (suffix8 n a v g h) /\
 PairMove n (S k) 0 (Returned (returnCount n a v g)) sameR
      1 (Placed w) sameR /\
 PairMove n (S (S k)) 1 (Placed w) sameR
      1 (Returned (countM ka i 3)) (frozenM ka i 1 w).
Proof.
 intros ka i w I A R F J.
 destruct (actual_carry _ _ _ _ _ _ R) as (_ & U & O & _).
 split;[rewrite <-A;apply (ShortMove n k nn v g h);fold ka;rewrite A;exact R|].
 split;[apply (move_place n k nn' a);[exact I|exact A|exact F|lia|exact (proj1 (proj2 (proj2 R)))]|].
 exact (move_full n k nn' a w I A F J U O).
Qed.
