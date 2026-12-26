From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e36_res lin3e36_resK lin3e213_pair lin3e115_entry lin3e220_choice lin3e222_child lin3e221_blocks lin3e221_place lin3e221_full lin3e221_loop lin3e222_values lin3e222_pair lin3e222_five lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition gates ka i t :=
 mergeOK ka i t /\ mergeOK ka (i+2) (S t) /\
 enables ka (i+4) (S t) /\ mergeOK ka (i+6) (S (S t)).
Definition cycleRear ka i t W := residueM ka (i+2) (S (2+t)) W.
Definition fourMore k := S (S (S (S k))).
Theorem finish_cycle n N k nn t W l r c z :
 let ka:=level n in let b:=basePair ka k in let i:=i6K ka b in
 i0K ka+1<=2*k -> 2*fourMore k<=N -> fitsK ka nn -> b+10<=nn ->
 gates ka i t -> S (S (sizeM ka))<=z -> (2*p4 z<=Z.of_nat W)%Z ->
 PairInv n N (S k) (S t) (Placed W) l r c ->
 let g:=cycleRear ka i t W in let w:=produced ka i t in
 (p4 z<=2*Z.of_nat (afterChild ka g))%Z /\
 (0<signedM ka (i+6) (S (S (2+t))) w)%Z /\
 exists s m, childNumbers ka (i+6) (S (S (2+t))) w s m /\
 c -[tm]->+ ascent ka (pending ka N (fourMore k) l)
   (blocks ka (i+6) (S (S t))) s m g r.
Proof.
 intros ka b i I J F Y (A & B & C & D) U R H g w.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (next_test ka i t K A B C D) as T.
 destruct (ample_guard ka _ _ _ z K B ltac:(lia) R) as (O & V).
 destruct (pay_bound ka z g K U V) as (Pay & Bound).
 unfold fourMore in J.
 assert (E1:basePair ka (S k)=b+2) by exact (proj1 (base_next _ _ I)).
 assert (E2:basePair ka (S (S k))=b+4) by (unfold basePair,b in *;unfold basePair in *;lia).
 assert (E3:basePair ka (S (S (S k)))=b+6) by (unfold basePair,b in *;unfold basePair in *;lia).
 assert (L1:i6K ka (basePair ka (S k))=i+2) by (unfold i,i6K;lia).
 assert (L2:i6K ka (basePair ka (S (S k)))=i+4) by (unfold i,i6K;lia).
 assert (L3:i6K ka (basePair ka (S (S (S k))))=i+6) by (unfold i,i6K;lia).
 assert (M:PairMove n (S k) (S t) (Placed W) sameR (S t)
   (Returned (countM ka (i+2) (S (2+t)))) (frozenM ka (i+2) (S t) W)).
 { rewrite <-L1. apply (FullMove n (S k) nn);fold ka;[exact F|lia|rewrite L1;exact B|rewrite L1;exact O]. }
 destruct (pair_step n N (S k) _ _ _ _ _ _ l r c ltac:(lia) M H)
   as (x & P & H1).
 assert (M2:PairMove n (S (S k)) (S t) (Returned (countM ka (i+2) (S (2+t)))) sameR
    (S (S t)) (Placed w) sameR).
 { unfold w,produced. rewrite <-L2. apply (PlaceMove n (S (S k)) nn);fold ka;
     [exact F|lia|rewrite L2;exact C]. }
 destruct (pair_step n N (S (S k)) _ _ _ _ _ _ _ (olderGap ka g r) x ltac:(lia) M2 H1)
   as (y & Q & H2).
 pose proof (carry_pair n N (S (S (S k))) nn (S (S t)) w g l r y J F) as Last.
 fold ka in Last. rewrite L3 in Last.
 destruct (Last ltac:(lia) D T Pay H2) as (Sign & s & m & Numbers & Path).
 split;[exact Bound|]. split;[exact Sign|]. exists s,m.
 exact (conj Numbers (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Q Path))).
Qed.
