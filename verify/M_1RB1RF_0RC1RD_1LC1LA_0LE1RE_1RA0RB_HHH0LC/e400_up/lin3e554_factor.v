From L3 Require lin3e238_poly lin3e238_range lin3e27_geo lin3e302_pure lin3e302_slope.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e302_pure.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e257_div.token lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e238_poly lin3e238_range lin3e302_slope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma coefficient3 a :
 multiplier lam2 (128*a) (1024*a^2)=weight3*(10+(lam2-1)*lift3 a).
Proof.
 unfold multiplier,spread,slope,lamNext,muL,lam2,lift3,slope3,weight3. cbv zeta. ring.
Qed.
Lemma factor3 P :
 factor P lam2=weight3*(10+(lam2-1)*lift3 (4^Z.of_nat P)).
Proof.
 unfold factor. rewrite <-coefficient3. f_equal.
 rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z.pow_add_r by lia.
 change (Z.of_nat 2) with 2. change (Z.of_nat 5) with 5.
 rewrite (Z.mul_comm 2),Z.pow_mul_r by lia. ring.
Qed.
