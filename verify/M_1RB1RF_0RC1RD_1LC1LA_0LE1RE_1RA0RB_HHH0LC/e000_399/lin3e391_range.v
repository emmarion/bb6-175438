From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_sz lin3e39_sz lin3e41_tow lin3e42_fast.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_peak lin3e257_forget lin3e257_jump lin3e289_part lin3e391_top lin3e288_class lin3e230_cost lin3e230_tight lin3e232_upper lin3e34_tr lin3e227_upper lin3e9_inv lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition empty_fields y : fields := (0%nat,N.of_nat (y-2),None,None).
Definition gap_at P v :=
 match v:fields with (_,_,_,Some f)=>thirdGap P f | _=>0 end.
Local Opaque sizeTest atR.
Lemma first_pair d r y q :
 LvD d -> (2<=q)%nat -> top_budget d r (empty_fields y) q ->
 let a:=sizeTest d (r,empty_fields y) in let b:=sizeTest d (moveR d (r,empty_fields y)) in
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
Lemma gap_three d r y :
 let a:=sizeTest d (r,empty_fields y) in let b:=sizeTest d (moveR d (r,empty_fields y)) in
 gap_at (dP d) (snd (jumpR d r (empty_fields y) 3))=thirdGap (dP d) (frozen (dP d) y a b).
Proof.
 unfold jumpR. change (3 <? 6)%nat with true.
 cbv beta iota zeta delta [atR Nat.iter sizeTest moveR fst snd markers empty_fields localNext gap_at frozen].
 reflexivity.
Qed.
Lemma upper_at d y a b :
 let P:=dP d in LvD d -> RegA P -> 4*a<=4^Z.of_nat P -> 0<=b ->
 thirdGap P (frozen P y a b)<=Z.of_nat y+32*p4 P.
Proof.
 intros P F H B C.
 destruct (cost_child _ H) as (_ & V & _). destruct H as (R & S0a & _).
 destruct F as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & D & _).
 fold P in O,D. fold (tollL P) in O,D.
 pose proof (A_big _ R) as U. pose proof (L_A _ R) as L. pose proof (n_A _ R) as N.
 pose proof (OGPE_R _ R) as E. pose proof (psiE0_R _ R S0a) as T.
 assert (G: Z.of_N (Z.to_N (gz (N.of_nat (y-2))+4*a-KR P-tollL P))<=Z.of_nat y+4^Z.of_nat P).
 { apply cap_z;unfold gz;lia. }
 assert (J:0<=128*4^Z.of_nat P*b) by (apply Z.mul_nonneg_nonneg;lia).
 rewrite p4_eq. unfold thirdGap.
 assert (M:Z.of_N (frozen P y a b)<=Z.of_nat y+32*4^Z.of_nat P).
 { unfold frozen. apply cap_z;lia. }
 lia.
Qed.
Lemma lower_at P y a b :
 RegA P -> 2*(2+3072*(p4 P*p4 P))<=Z.of_nat y ->
 0<=a -> 4*b<=4^Z.of_nat P ->
 Z.of_nat y<=2*thirdGap P (frozen P y a b).
Proof.
 intros H E A D.
 destruct (cost_child _ H) as (_ & _ & C).
 pose proof (cost_merge _ _ H D) as M. unfold MRof in M.
 unfold thirdGap,frozen,gz. cbv zeta.
 set (g:=Z.of_N (N.of_nat (y-2))-4+4*a-KR P-tollL P).
 pose proof (no_loss g) as G. unfold g in G.
 match goal with |- context [Z.of_N (Z.to_N ?z)] => pose proof (no_loss z) as J end.
 unfold g in *. lia.
Qed.
