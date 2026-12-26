From L3 Require lin3b1_jump lin3e19_cert lin3e221_loop lin3e223_place lin3e226_space lin3e227_upper lin3e228_free lin3e229_facts lin3e230_cost lin3e27_law lin3e27_merge lin3e34_tr lin3e42_fast lin3e93_sweep lin3e9_inv lin3e9_unit lin3m2_ahalf lin3r13_psi lin3t_round.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e27_merge lin3e9_unit lin3e9_inv lin3m2_ahalf lin3e27_law lin3e221_loop lin3e223_place lin3e226_space lin3e42_fast lin3e34_tr lin3e227_upper lin3e228_free lin3e229_facts lin3e19_cert lin3e230_cost lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition frozen P y a b :=
 let g:=Z.to_N (gz (N.of_nat (y-2))+4*a-KR P-tollL P) in
 Z.to_N (Z.of_N g-4-(128*4^Z.of_nat P*b+PEc (S P) (KR P) true-psi (FE (2*S P+2) tE) 0)
    -Z.of_nat (cOv (2*S P+2))).
Lemma no_loss z : z<=Z.of_N (Z.to_N z).
Proof. destruct (Z_le_dec 0 z);[rewrite Z2N.id by lia;lia|lia]. Qed.
Lemma frozen_room n y a b :
 p4 (exitSize n)<=Z.of_nat y -> 0<=a -> boundedU (level n) b ->
 let P:=upperP (level n) in
 Z.of_nat y<=2*thirdGap P (frozen P y a b).
Proof.
 intros Y A (_ & _ & D) P. fold P in D.
 assert (H:RegA P) by exact (regA_PL (level n) 1 ltac:(unfold level;lia)).
 destruct (cost_child _ H) as (_ & _ & C).
 pose proof (cost_merge _ _ H D) as M. unfold MRof in M.
 pose proof (exit_reserve _ _ Y) as E. cbv zeta in E. fold P in E.
 unfold thirdGap,frozen,gz. cbv zeta.
 set (g:=Z.of_N (N.of_nat (y-2))-4+4*a-KR P-tollL P).
 pose proof (no_loss g) as G. unfold g in G.
 match goal with |- context [Z.of_N (Z.to_N ?z)] => pose proof (no_loss z) as J end.
 unfold g in *. lia.
Qed.
Definition funded ka y (st:lst) :=
 let P:=upperP ka in
 match st with (_,_,Some _,Some gf) =>
 debB (2*P+3)=true /\ 0<=U16' P /\ Z.of_nat y<=2*thirdGap P gf
 | _ => False end.
Local Opaque upperP KR PEc cOv tollL psi lin3e38_up.newLv lin3e224_cross.bigSix debB debc U16'.
Theorem two_funded n y a r s :
 let ka:=level n in let st:=afterL ka a (N.of_nat (y-2)) in
 p4 (exitSize n)<=Z.of_nat y -> 0<=a -> UpPre ka r st -> fits ka r st ->
 funded ka y (putL ka s (putL ka r st)).
Proof.
 intros ka st Y A H F.
 destruct (cost_child (upperP ka) (regA_PL ka 1 ltac:(unfold ka,level;lia))) as (D & U & _).
 pose proof (proj1 (high_last ka r st ltac:(unfold ka,level;lia) H F)) as B.
 exact (conj D (conj U (frozen_room n y a _ Y A B))).
Qed.
