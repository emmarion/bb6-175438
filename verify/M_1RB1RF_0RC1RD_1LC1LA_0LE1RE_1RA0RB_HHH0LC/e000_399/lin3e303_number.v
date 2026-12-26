From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvl lin3e259_index lin3e263_age lin3e39_inst.
Import ListNotations.
From L3 Require Import lin3e302_limit lin3e27_geo.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition row_mode A b i :=
 match i with 0=>established A 1 b | 1=>established (A/4) 0 b | _=>created end.
Definition row_date b i n :=
 (match i with 0=>16*b | 1=>4*b | _=>0 end)+4^S n.
Definition marks A b i n :=
 match i with 0=>A-2+8*b+2*4^n | 1=>A/4-2+2*b+2*4^n | _=>2*4^n-1 end.
Definition capacity ka i N q :=
 let P:=PL ka (S i) in let l:=lamT i in let k:=kapT ka i in
 let M:=((4^Z.of_nat P-(12*Z.of_nat P+16))/4)%Z in
 ((l^Z.of_nat N*vL l k (M+1)-1)/(muL l^Z.of_nat N*l^Z.of_nat (q-1)))%Z.
Fixpoint ceiling ka A b i n {struct n} : Z :=
 let N:=marks A b i n in let C:=capacity ka i (N+2*4^n) (4^S n) in
 match n with
 | 0=>C
 | S h=>Z.min C (pull (PL ka (S i)) (lamT i) N (ceiling ka A b (S i) h))
 end.
Lemma next_mode A b i : older (row_mode A b i)=row_mode A b (S i).
Proof. destruct i as [|[|i]];reflexivity. Qed.
Lemma next_row_date A b i n :
 upperTime (row_mode A b i) (row_date b i (S n))=row_date b (S i) n.
Proof.
 unfold upperTime,row_date. rewrite (Nat.pow_succ_r' 4 (S n)).
 destruct i as [|[|i]];cbn [row_mode omitted].
 - replace (16*b+4*4^S n) with ((4*b+4^S n)*4) by lia.
   rewrite Nat.div_mul by lia. lia.
 - replace (4*b+4*4^S n) with ((b+4^S n)*4) by lia.
   rewrite Nat.div_mul by lia. lia.
 - replace (0+4*4^S n) with ((0+4^S n)*4) by lia.
   rewrite Nat.div_mul by lia. lia.
Qed.
Lemma markers_exact A b i n :
 let mode:=row_mode A b i in let Q:=row_date b i n in
 countAt mode Q=marks A b i n /\
 countAt mode (Q+(4^S n-1))=marks A b i n+2*4^n.
Proof.
 cbv zeta. unfold row_date,marks. rewrite (Nat.pow_succ_r' 4 n).
 pose proof (Nat.pow_nonzero 4 n ltac:(lia)).
 destruct i as [|[|i]];cbn [row_mode countAt];try unfold markerAt.
 - split.
   + replace (16*b+4*4^n+1) with (1+(8*b+2*4^n)*2) by lia.
     rewrite Nat.div_add by lia. change (1/2) with 0. lia.
   + replace (16*b+4*4^n+(4*4^n-1)+1) with ((8*b+4*4^n)*2) by lia.
     rewrite Nat.div_mul by lia. lia.
 - split.
   + replace (4*b+4*4^n+1) with (1+(2*b+2*4^n)*2) by lia.
     rewrite Nat.div_add by lia. change (1/2) with 0. lia.
   + replace (4*b+4*4^n+(4*4^n-1)+1) with ((2*b+4*4^n)*2) by lia.
     rewrite Nat.div_mul by lia. lia.
 - split.
   + replace (0+4*4^n-1) with (1+(2*4^n-1)*2) by lia.
     rewrite Nat.div_add by lia. reflexivity.
   + replace (0+4*4^n+(4*4^n-1)-1) with ((2*4^n-1+2*4^n)*2) by lia.
     rewrite Nat.div_mul by lia. reflexivity.
Qed.
