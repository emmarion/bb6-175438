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
From L3 Require Import lin3e36_res lin3e212_short lin3e36_resK lin3e115_entry lin3e212_place lin3e218_pair lin3e16_res lin3e78_old lin3e219_path lin3e220_choice lin3e221_blocks lin3e221_place lin3e221_full lin3e221_partial.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition level n := S (S n)+2.
Definition basePair ka k := 2*k-1-i0K ka.
Definition pending ka N k l :=
 resN l (map (lin3e78_old.chk ka) (seq (2*k+1) (N-2*k))).
Definition PairInv n N k t p l r c :=
 let ka:=level n in let b:=basePair ka k in
 i0K ka+1<=2*k /\ 2*k<=N /\
 pairState ka b t p (pending ka N k l) r c.
Lemma base_next ka k : i0K ka+1<=2*k ->
 basePair ka (S k)=basePair ka k+2 /\ i6K ka (basePair ka k)=2*k+1.
Proof. unfold basePair,i6K. lia. Qed.
Lemma split_pending ka N k l :
 i0K ka+1<=2*k -> 2*S k<=N ->
 pending ka N k l=two_more ka (basePair ka k) (pending ka N (S k) l).
Proof.
 intros I J. unfold pending,two_more. rewrite (proj2 (base_next _ _ I)).
 replace (N-2*k) with (S (S (N-2*S k))) by lia.
 replace (2*S k+1) with (S (S (2*k+1))) by lia. apply rest_pair.
Qed.
Definition sameR (r:side):=r.
Inductive PairMove (n k:nat) : nat -> Phase -> (side->side) ->
                                 nat -> Phase -> (side->side) -> Prop :=
 | ShortMove nn v g h :
   let ka:=level n in let b:=basePair ka k in
   ready_pair n nn b v g h ->
   PairMove n k 0 (Placed (tailgap ka b v)) (rearTrains n g h)
     0 (Returned (returnCount n b v g)) (suffix8 n b v g h)
 | PlaceMove nn t m :
   let ka:=level n in let b:=basePair ka k in let i:=i6K ka b in
   fitsK ka nn -> b+4<=nn -> enables ka i t ->
   PairMove n k t (Returned m) sameR
      (S t) (Placed (gapAfter ka i t m)) sameR
 | FullMove nn t w :
   let ka:=level n in let b:=basePair ka k in let i:=i6K ka b in
   fitsK ka nn -> b+4<=nn -> mergeOK ka i t -> overOK ka i t w ->
   PairMove n k t (Placed w) sameR
      t (Returned (countM ka i (2+t))) (frozenM ka i t w).
Theorem move_sound n k t p f u q j l r c :
 PairMove n k t p f u q j ->
 let ka:=level n in let b:=basePair ka k in
 pairState ka b t p (two_more ka b l) (f r) c ->
 exists c', c -[tm]->+ c' /\ pairState ka (b+2) u q l (j r) c'.
Proof.
 intro M. assert (K:3<=level n) by (unfold level;lia).
 destruct M as [nn v g h ka b H|nn t m ka b i F J E|nn t w ka b i F J E O];
   intros _ka _b A.
 - exact (proj2 (proj2 (proj2 (partial_merge n nn b v l g h r c H A)))).
 - exact (proj2 (placement ka nn b t m l r c K F J E A)).
 - exact (proj2 (proj2 (complete_merge ka nn b t w l r c K F J E O A))).
Qed.
Theorem pair_step n N k t p f u q j l r c :
 2*S k<=N -> PairMove n k t p f u q j ->
 PairInv n N k t p l (f r) c ->
 exists c', c -[tm]->+ c' /\ PairInv n N (S k) u q l (j r) c'.
Proof.
 intros J M (I & _ & A). rewrite (split_pending _ _ _ _ I J) in A.
 destruct (move_sound _ _ _ _ _ _ _ _ _ r _ M A) as (x & P & B).
 exists x. split;[exact P|]. unfold PairInv. cbv zeta.
 rewrite (proj1 (base_next _ _ I)). split;[lia|exact (conj J B)].
Qed.
Inductive Chain n : nat -> nat -> Phase -> side -> nat -> nat -> Phase -> side -> Prop :=
 | OneMove k t p f u q j r :
   PairMove n k t p f u q j ->
   Chain n k t p (f r) (S k) u q (j r)
 | ThenMove k t p r h u q g v x y s :
   Chain n k t p r h u q (g s) -> PairMove n h u q g v x y ->
   Chain n k t p r (S h) v x (y s).
Theorem iterate_pairs n N k t p r h u q s l c :
 Chain n k t p r h u q s -> 2*h<=N ->
 PairInv n N k t p l r c ->
 exists c', c -[tm]->+ c' /\ PairInv n N h u q l s c'.
Proof.
 intro H. induction H as [k t p f u q j r M|k t p r h u q g v x y s H IH M];intros J A.
 - exact (pair_step _ _ _ _ _ _ _ _ _ _ r _ J M A).
 - destruct (IH ltac:(lia) A) as (z & P & V).
   destruct (pair_step _ _ _ _ _ _ _ _ _ _ s _ J M V) as (z' & R & Z0).
   exists z'. exact (conj (progress_trans _ _ _ _ P R) Z0).
Qed.
