From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e27_merge.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e236_deposit lin3e40_l3.
Import ListNotations.
From L3 Require Import lin3e238_cross lin3e42_fast lin3e38_lvl lin3e229_hit lin3e28_cert lin3e245_window lin3e245_last lin3e245_mod lin3e245_lift.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma priced3 ka b c :
 (3<=ka)%nat -> 0<=b -> 0<=c ->
 let P:=front3 ka in
 let G:=Z.to_N ((128*4^Z.of_nat P+1)*b+OGc (S P) (KR P) true) in
 Z.of_N (Z.to_N (gz G+4*c-KR P-tollL P))=hitCost P b c.
Proof.
 intros K B C P G. pose proof (lvg3_K ka K) as H. change (PL ka 2) with (front3 ka) in H. fold P in H.
 destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A & D & _).
 fold (tollL P) in A,D.
 assert (L:0<=(128*4^Z.of_nat P+1)*b).
 { apply Z.mul_nonneg_nonneg;[pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia));lia|exact B]. }
 unfold gz,G,hitCost. rewrite (Z2N.id ((128*4^Z.of_nat P+1)*b+_)) by lia.
 apply Z2N.id. lia.
Qed.
Definition passes3 ka k d st :=
 match st with
 | (_,_,Some g,Some _) =>
 let Y:=hitValue (front3 ka) (frontLast ka d st) (Z.of_N g) in
 0<=Y /\ 2*Y<=5*4^Z.of_nat (even4 ka) /\
 winC (even4 ka) (ka+7) (ka+8) k (Z.to_N Y mod 4^N.of_nat (S (ka+8)))=true
 | _ => False end.
Lemma test3 ka k b c d g : (3<=ka)%nat -> lifts3 ka k ->
 bounded3 ka b -> bounded3 ka c -> bounded3 ka d -> b<=d ->
 g=hitCost (front3 ka) b c ->
 let Y:=hitValue (front3 ka) d g in
 0<=Y /\ 2*Y<=5*4^Z.of_nat (even4 ka) /\
 winC (even4 ka) (ka+7) (ka+8) k (Z.to_N Y mod 4^N.of_nat (S (ka+8)))=true.
Proof.
 intros K W (B & B0 & _) (C & C0 & C1) (_ & _ & D1) L ->.
 cbv zeta. rewrite hit_closed by exact (proj1 (regA_PL ka 2 K)).
 destruct (hit_band _ _ _ _ (proj1 (regA_PL ka 2 K)) (conj B0 L) C0 C1 D1) as (T & U).
 exact (conj T (conj U (lifted_front _ _ _ T W (front_mod _ _ _ _ K B C)))).
Qed.
