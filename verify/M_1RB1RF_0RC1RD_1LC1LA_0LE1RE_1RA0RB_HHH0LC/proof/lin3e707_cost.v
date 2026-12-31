From L3 Require Import e111_conv_to_int.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require lin3e93_sweep.
Import lin3e111_marg lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* Every row met at the exponent p is shorter than (8p+20)^2, so its
   cost is quadratic in p and tiny against the reserve 4^p. *)
Lemma fine_cost p q :
 (96<=p)%nat -> Z.of_nat q<=(8*Z.of_nat p+20)^2 -> 1048576*BQ q<=p4 p.
Proof.
 intros P Q.
 assert (G:1048576*(104*(8*Z.of_nat p+20)^2+456)<=p4 p).
 { clear Q. induction P as [|p P IH];[apply Z.leb_le;reflexivity|]. rewrite fourS. nia. }
 unfold BQ,passesZ. lia.
Qed.
Theorem small_cost p q :
 (128<=p)%nat -> (q<=(4*p+16)^2)%nat -> BQ q<=p4 p.
Proof.
 intros P Q. rewrite Nat.pow_2_r in Q. pose proof (fine_cost p q ltac:(lia) ltac:(nia)). unfold BQ,passesZ in *. lia.
Qed.
