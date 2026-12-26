From L3 Require lin3e227_upper lin3e229_hit lin3e251_deposit lin3e27_merge lin3e38_lvl lin3e41_tow lin3e9_inv lin3e9_unit.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e38_lvl lin3e41_tow.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e227_upper lin3e27_merge lin3e229_hit lin3e251_deposit.
Local Open Scope nat_scope.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition train_cost P b c :=
 let G:=Z.to_N ((128*4^Z.of_nat P+1)*b+OGc (S P) (KR P) true) in
 Z.to_N (gz G+4*c-KR P-tollL P).
Lemma train_price d b c :
 LvD d -> 0<=b -> 0<=c ->
 Z.of_N (train_cost (dP d) b c)=hitCost (dP d) b c.
Proof.
 intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A & D & _) B C.
 set (P:=dP d) in *. fold (tollL P) in A,D.
 assert (L:0<=(128*4^Z.of_nat P+1)*b).
 { apply Z.mul_nonneg_nonneg;[pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia));lia|exact B]. }
 unfold train_cost,gz,hitCost. rewrite (Z2N.id ((128*4^Z.of_nat P+1)*b+_)) by lia.
 apply Z2N.id. lia.
Qed.
Lemma front_eq ka : front4 ka=PL ka 3. Proof. reflexivity. Qed.
Local Opaque PL AP mZ KR tollL OGc hitValue hitCost lin3e40_w4.c4h lin3e39_inst.cT lin3e39_inst.kapT lin3e39_inst.lamT lin3e39_link.scG.
Local Opaque train_cost.
