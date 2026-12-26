From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require lin3f27_link lin3y03_level lin3w54_wfast lin3xe2_test lin3xs4_reg lin3xs4_fast.
From L3 Require Import lin3w48_pow lin3w48_fast lin3xe2_num lin3xe2_reg lin3xt5_log lin3xt5_row lin3xt5_tab lin3xt5_base lin3xt5_line lin3ya2_uni.
Import ListNotations.
Local Open Scope Z_scope.
(* the rows from three up of the product checker (lin3xs4_reg.tailT) *)
Definition tailL (k z:nat) (X U2:Z) (f2:lin3f27_link.front) (rows:list (Z*rkind)) : bool := okL k X &&& (let T:=ltv k X (S z) in match rows with nil => false | (U3,k3)::us =>
 let M4:=(U3-9)/4 in let vs:=fill (S z) M4 us in let M3:=(U2-9)/4 in let f3:=nextF f2 U3 M3 k3 in
 (9<=?U2) &&& thirdN k X T U3 M3 k3 &&& endT f3 (upF f3 M4 vs) &&& upN k X T 0 M4 vs end).
Lemma tail_l k z X U2 f2 rows : tailL k z X U2 f2 rows=true -> lin3xs4_reg.tailT k z X U2 f2 rows=true.
Proof.
 unfold tailL,lin3xs4_reg.tailT. cbv zeta. intro H. apply both in H. destruct H as (O & H). destruct rows as [|(U3,k3) us];[exact H|]. splits H.
 rewrite H. repeat match goal with E:thirdN _ _ _ _ _ _=true |- _ => rewrite (third_a k _ (S z) (3+z) O _ _ _ E);clear E
  | E:upN _ _ _ _ _ _=true |- _ => rewrite (up_a k _ (S z) (3+z) O _ _ _ E);clear E | E:endT _ _=true |- _ => rewrite E;clear E end. reflexivity.
Qed.
Definition tailN (k z:nat) (X U2:Z) (f2:lin3f27_link.front) (rows:list (Z*rkind)) : bool := if tailL k z X U2 f2 rows then true else lin3xs4_fast.q_xs4_reg_tailT k z X U2 f2 rows.
Theorem tailN_ok k z X U2 f2 rows : tailN k z X U2 f2 rows=lin3xs4_reg.tailT k z X U2 f2 rows. Proof. unfold tailN. rewrite lin3xs4_fast.q_xs4_reg_tailT_ok. exact (keep _ _ (tail_l k z X U2 f2 rows)). Qed.
