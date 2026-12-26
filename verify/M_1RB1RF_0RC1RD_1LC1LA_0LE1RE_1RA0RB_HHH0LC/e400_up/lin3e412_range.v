From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e216_room lin3e213_train.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_peak lin3e257_forget lin3e257_jump lin3e289_part lin3e288_class lin3e214_end lin3e391_top lin3e391_range lin3e230_cost lin3e230_tight lin3e276_stop lin3e277_rows lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition cleared (i y:nat) : fields := (i,N.of_nat (y-2),None,None).
Local Opaque sizeTest atR.
Lemma marked_pair d r i y q :
 LvD d -> (2<=q)%nat -> top_budget d r (cleared i y) q ->
 let a:=sizeTest d (r,cleared i y) in let b:=sizeTest d (moveR d (r,cleared i y)) in
 0<=a /\ 4*a<=4^Z.of_nat (dP d) /\ 0<=b /\ 4*b<=4^Z.of_nat (dP d).
Proof.
 intros D Q (N & M & s & H & I & F) a b.
 pose proof (earlier d q r _ D N M 0%nat ltac:(lia)) as A.
 pose proof (earlier d q r _ D N M 1%nat ltac:(lia)) as B.
 change (a<=dM d) in A. change (b<=dM d) in B.
 assert (P:0<=a).
 { unfold a. rewrite <-H. unfold a in A. rewrite <-H in A.
   exact (proj1 (proj2 (valid_size d s r D I F A))). }
 pose proof (max_width d D).
 assert (U:a<=b) by exact (proj2 (rising _ _ (proj1 (proj2 D)) N)). lia.
Qed.
Local Transparent sizeTest atR.
Lemma marked_gap d r i y :
 let a:=sizeTest d (r,cleared i y) in let b:=sizeTest d (moveR d (r,cleared i y)) in
 gap_at (dP d) (snd (jumpR d r (cleared i y) 3))=thirdGap (dP d) (frozen (dP d) y a b).
Proof.
 unfold jumpR. change (3 <? 6)%nat with true.
 cbv beta iota zeta delta [atR Nat.iter sizeTest moveR fst snd markers cleared localNext gap_at frozen].
 reflexivity.
Qed.
Lemma ample_gap d e r i y :
 let P:=dP d in
 LvD d -> RegA P -> (Pnx P<=e)%nat ->
 p4 (S e)<=Z.of_nat y ->
 top_budget d r (cleared i y) 4 ->
 p4 (S e)<=2*gap_at P (snd (jumpR d r (cleared i y) 3)).
Proof.
 intros P D R High Y H.
 destruct (marked_pair d r i y 4 D ltac:(lia) H) as (A & B & C & F).
 unfold P. rewrite marked_gap. fold P.
 pose proof (compare_p4 (P+P+7) e ltac:(unfold Pnx in High;lia)) as U. rewrite !p4plus in U.
 change (p4 7) with 16384 in U.
 pose proof (four_pos P).
 assert (E:2*(2+3072*(p4 P*p4 P))<=Z.of_nat y) by (rewrite fourS in Y;nia).
 pose proof (lower_at P y _ _ R E A F) as Min. lia.
Qed.
Lemma excludes_short d e r v :
 (Pnx (dP d)<=e)%nat -> p4 (S e)<=2*gap_at (dP d) v -> ~last_test d r v.
Proof.
 intros B W. pose proof (compare_p4 (S (Pnx (dP d))) (S e) ltac:(lia)).
 destruct v as [[[i G] [g|]] [f|]];cbn [last_test];try tauto.
 cbn [gap_at] in W. unfold short_input. intros (_ & _ & H0). lia.
Qed.
