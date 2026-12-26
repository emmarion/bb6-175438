From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e21_res.
Import ListNotations.
From L3 Require Import lin3e356_width lin3c7_cross lin3e35_cst lin3e356_size.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma first_width : (Z.of_nat (pair_width 5 1) mod 4=0)%Z.
Proof. rewrite pair_size. unfold chunkN,tokenN,Wk,wk,hk,Yk,Cn.
 rewrite (Cz_K 5 ltac:(lia)),!val_fast,<-!lowWL_eq.
 (match goal with |- @eq _ _ ?y => vm_cast_no_check (eq_refl y) | |- Z.lt _ _ => vm_cast_no_check (eq_refl Lt) end). Qed.
