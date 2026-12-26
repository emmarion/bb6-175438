From BusyCoq Require BB62 TM.
From L3 Require lin3ex1_branch lin3ex4_reg lin3i22_rear lin3v05_end lin3x32_frame lin3x52_kid lin3x54_level lin3x56_kid lin3x61_kid lin3x65_level lin3x70_kid lin3x78_kid lin3x82_kid lin3y03_kid.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia Bool.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3y03_level lin3ex4_kid.
Local Open Scope nat_scope.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Definition allT (n0 z:nat) (r:RegLevel) : bool :=
 if Nat.eqb (level (S n0) mod 4) 0
 then if kidX n0 z r then true else if kidY n0 z r then true else if kidO n0 z r then true else if lin3y03_kid.kidT n0 z (Z.to_nat (gC r mod 4)) r then true else lin3ex1_branch.switchT n0 z r
 else if lin3ex4_reg.prodT n0 z r then true else if lin3x54_level.regT1 n0 z r then true else if lin3x65_level.regT3 n0 z r then true else regT n0 z r.
Theorem all_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> allT n0 z r=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n0) (S z) false (Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H M. unfold allT in H. rewrite (proj2 (Nat.eqb_neq _ _) M) in H.
 destruct (lin3ex4_reg.prodT n0 z r) eqn:E1;[exact (lin3ex4_reg.prod_level n0 z r src Start Nx E1)|].
 destruct (lin3x54_level.regT1 n0 z r) eqn:E2;[exact (lin3x54_level.wide_one_level n0 z r src Start Nx E2)|].
 destruct (lin3x65_level.regT3 n0 z r) eqn:E3;[exact (lin3x65_level.fold_wide_level n0 z r src Start Nx E3)|].
 exact (reg_level n0 z r src Start Nx H).
Qed.
Theorem all_line n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> allT n0 z r=true -> level (S n0) mod 4=0 ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Proof.
 intros Start Nx H M. unfold allT in H. rewrite (proj2 (Nat.eqb_eq _ _) M) in H.
 destruct (kidX n0 z r) eqn:E1;[exact (x_line n0 z r src Start Nx E1)|].
 destruct (kidY n0 z r) eqn:E2;[exact (y_line n0 z r src Start Nx E2)|].
 destruct (kidO n0 z r) eqn:E3;[exact (o_line n0 z r src Start Nx E3)|].
 destruct (lin3y03_kid.kidT n0 z (Z.to_nat (gC r mod 4)) r) eqn:E4;[exact (lin3y03_kid.kid_line n0 z _ r src Start Nx E4)|].
 exact (lin3ex1_branch.switch_line n0 z r src Start Nx H).
Qed.
Ltac cut_all H := repeat (apply both in H;let A:=fresh "A" in destruct H as (H & A)).
Ltac put_all := repeat match goal with A:?b=true |- context [?b] => rewrite A end.
Ltac sub T K r H := unfold T,K in *;cbv zeta in *;
 cut_all H;
 repeat match goal with A:(gC r mod 4=?_)%Z=true |- _ => apply Z.eqb_eq in A;rewrite A in * end;
 destruct r as [s o w Q0 C0 l];cbn [gS gR gW gQ gC] in *;destruct s,o,w;try discriminate H;put_all;reflexivity.
Theorem sub_void n0 z r : lin3x52_kid.voidT n0 z r=true -> kidX n0 z r=true.
Proof. intro H. sub lin3x52_kid.voidT kidX r H. Qed.
Theorem sub_two n0 z r : lin3x61_kid.twoT n0 z r=true -> kidX n0 z r=true.
Proof. intro H. sub lin3x61_kid.twoT kidX r H. Qed.
Theorem sub_two2 n0 z r : lin3x82_kid.twoT n0 z r=true -> kidX n0 z r=true.
Proof. intro H. sub lin3x82_kid.twoT kidX r H. Qed.
Theorem sub_zero n0 z r : lin3x70_kid.zeroT n0 z r=true -> kidX n0 z r=true.
Proof. intro H. sub lin3x70_kid.zeroT kidX r H. Qed.
Theorem sub_one n0 z r : lin3x78_kid.oneT1 n0 z r=true -> kidX n0 z r=true.
Proof. intro H. sub lin3x78_kid.oneT1 kidX r H. Qed.
Theorem sub_three n0 z r : lin3x56_kid.threeT n0 z r=true -> kidO n0 z r=true.
Proof. intro H. sub lin3x56_kid.threeT kidO r H. Qed.
Definition all_all := (all_level,all_line,sub_void,sub_two,sub_two2,sub_zero,sub_one,sub_three).
