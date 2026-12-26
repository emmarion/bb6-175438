From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e27_merge lin3e9_unit lin3e9_inv lin3e28_cert lin3e38_sz lin3e223_place lin3e224_cross lin3e38_fin lin3e227_upper lin3e229_window lin3e229_hit lin3e229_facts.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma priced_gap ka b c :
 (3<=ka)%nat -> 0<=b -> 0<=c ->
 let P:=upperP ka in
 let G:=Z.to_N ((128*4^Z.of_nat P+1)*b+OGc (S P) (KR P) true) in
 Z.of_N (Z.to_N (gz G+4*c-KR P-tollL P))=hitCost P b c.
Proof.
 intros K B C P G. pose proof (lvk2_K ka K) as H. fold (upperP ka) in H. fold P in H.
 destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A & D & _).
 fold (tollL P) in A,D.
 assert (L:0<=(128*4^Z.of_nat P+1)*b).
 { apply Z.mul_nonneg_nonneg;[pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia));lia|exact B]. }
 unfold gz,G,hitCost. rewrite (Z2N.id ((128*4^Z.of_nat P+1)*b+_)) by lia.
 apply Z2N.id. lia.
Qed.
Definition passesU ka k d st :=
 match st with
 | (_,_,Some g,Some _) =>
 let Y:=hitValue (upperP ka) (highLast ka d st) (Z.of_N g) in
 0<=Y /\ 2*Y<=5*4^Z.of_nat (qHigh ka) /\
 winC (qHigh ka) (ka+5) (ka+6) k (Z.to_N Y mod 4^N.of_nat (S (ka+6)))=true
 | _ => False end.
Lemma testU ka k b c d g : (3<=ka)%nat -> lifts ka k ->
 boundedU ka b -> boundedU ka c -> boundedU ka d -> b<=d ->
 g=hitCost (upperP ka) b c ->
 let Y:=hitValue (upperP ka) d g in
 0<=Y /\ 2*Y<=5*4^Z.of_nat (qHigh ka) /\
 winC (qHigh ka) (ka+5) (ka+6) k (Z.to_N Y mod 4^N.of_nat (S (ka+6)))=true.
Proof.
 intros K W (B & B0 & _) (C & C0 & C1) (_ & _ & D1) L ->.
 cbv zeta. rewrite hit_closed by exact (regP2 ka K).
 destruct (hit_band _ _ _ _ (regP2 ka K) (conj B0 L) C0 C1 D1) as (T & U).
 exact (conj T (conj U (lifted_window _ _ _ T W (hit_mod _ _ _ _ K B C)))).
Qed.
