From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e36_res lin3e36_resK lin3e115_entry lin3e211_gate lin3e92_crossz lin3e83_law lin3e94_reg lin3e92_inv lin3e220_front lin3e220_choice lin3e221_place lin3e221_full lin3e221_loop.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition smallIndex ka i j :=
 (4*Z.of_nat i+2*Z.of_nat j+2*Z.of_nat ka+15<=pK ka)%Z.
Lemma regular_index ka i t :
 3<=ka -> valOKh ka i (2+t) -> smallIndex ka i (2+t) -> mergeOK ka i t.
Proof.
 intros K V B. unfold smallIndex in B.
 assert (X:expOK i (2+t)) by (unfold expOK,valOKh in *;lia).
 split.
 - split;[exact (valOKh_valOK ka K _ _ V)|].
   apply (cap_exp ka K);[lia|exact X|exact B].
 - split;[exact V|]. unfold bandR. apply Z.leb_le.
   apply (proj1 (bandT_rem ka K i (2+t) ltac:(lia) X)).
   apply (band_exp ka K);[lia|exact X|lia].
Qed.
Theorem next_placement_guard n k nn t :
 let ka:=level n in let i:=2*k+1 in
 i0K ka+1<=2*k -> fitsK ka nn -> basePair ka k+6<=nn ->
 mergeOK ka i t -> smallIndex ka (i+2) (2+t) ->
 PairMove n (S k) t (Returned (countM ka i (2+t))) sameR
   (S t) (Placed (gapAfter ka (i+2) t (countM ka i (2+t)))) sameR.
Proof.
 intros ka i I F J (_ & V & _) B.
 assert (E:i6K ka (basePair ka (S k))=i+2) by
    (rewrite (proj2 (base_next ka (S k) ltac:(lia)));unfold i;lia).
 destruct (regular_index ka (i+2) t ltac:(unfold ka,level;lia)
    ltac:(unfold valOKh in *;lia) B) as (A & _).
 rewrite <-E. apply (PlaceMove n (S k) nn);fold ka.
 - exact F.
 - rewrite (proj1 (base_next _ _ I)). lia.
 - rewrite E. exact A.
Qed.
Definition w14 := gapAfter 5 13 1 (countM 5 11 3).
Lemma fit14 : fitsK 5 11.
Proof.
 unfold fitsK. change (i0K 5) with 4. unfold PbK.
 pose proof (PZ 5 ltac:(lia)). pose proof (lZ 5 ltac:(lia)). lia.
Qed.
Lemma range_five i j : i<=15 -> j<=4 -> smallIndex 5 i j.
Proof.
 intros I J. unfold smallIndex,pK.
 pose proof (PZ 5 ltac:(lia)). pose proof (lZ 5 ltac:(lia)). lia.
Qed.
Lemma move14 :
 PairMove 1 6 1 (Returned (countM 5 11 3)) sameR 2 (Placed w14) sameR.
Proof.
 destruct (entry10 _ _ gate5) as (_ & T).
 destruct (prepare3 5 11 ltac:(lia) T) as (_ & _ & D).
 destruct T as (V & C & B).
 exact (next_placement_guard 1 5 11 1 ltac:(change (5<=10);lia)
   fit14 (le_n 11) (conj (conj D C) (conj V B)) (range_five 13 3 ltac:(lia) ltac:(lia))).
Qed.
Lemma merge15 : mergeOK 5 15 2.
Proof.
 apply regular_index;[lia| |apply range_five;lia].
 unfold valOKh. change (20<=60-6-8*2)%Z. lia.
Qed.
