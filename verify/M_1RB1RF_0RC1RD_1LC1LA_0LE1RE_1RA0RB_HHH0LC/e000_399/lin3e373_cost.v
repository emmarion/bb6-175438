From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e20_zone lin3e35_kap lin3e222_child lin3e203_ret lin3e233_mark lin3e233_train lin3e230_fire lin3e366_train lin3e373_return lin3e371_drain lin3e371_end lin3e224_cross lin3e366_join lin3e359_end lin3e359_scale lin3e209_supply lin3e222_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition jumpBudget ka d :=
 let z:=depthD ka in let e:=throughD ka z in
 (power (next_size (P0K ka))+power z+power e+2*power (jumpSize ka e)<=d)%Z.
Lemma scales_jump ka :
 scales3 (third ka) (throughD ka (depthD ka)-2).
Proof.
 unfold scales3,throughD,endHeight,qHigh,depthD,sizeD,z3,above,childWidth,
   spanD,next_size,end_size,tsize,third,upperP,Pnx,PK. lia.
Qed.
Lemma jump_formula ka :
 5*jumpSize ka (throughD ka (depthD ka))=61*next_size (P0K ka)+105.
Proof.
 unfold jumpSize,third,throughD,endHeight,qHigh,depthD,sizeD,z3,above,childWidth,
   spanD,next_size,end_size,tsize,upperP,Pnx,PK. lia.
Qed.
Lemma jump_six :
 Z.of_nat (jumpSize 6 (throughD 6 (depthD 6)))=1915482%Z.
Proof.
 pose proof (f_equal Z.of_nat (jump_formula 6)) as E.
 rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,scale_six in E. lia.
Qed.
