From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e16_child lin3e65_child lin3e69_lci lin3e69_size lin3e29_first lin3e606_offset lin3e213_train lin3b1_jump lin3e17_abs lin3e17_val lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma ff_scaled p : exists f, FF p=4*f.
Proof.
 unfold FF. rewrite <-p4_eq. replace (p+2)%nat with (S (S p)) by lia.
 rewrite fourS. eexists. reflexivity.
Qed.
Lemma ucr_one p y : UcR p y 4 mod 4=1.
Proof.
 destruct (ff_scaled p) as [f H]. unfold UcR. rewrite H.
 replace (22*(4*f)^2-120*(Z.of_nat p+3)*(4*f+1)-127-30*(4*f)*y-15*(4-4))
 with (4*(88*f*f-30*(Z.of_nat p+3)*(4*f+1)-32-30*f*y)+1) by ring. lia.
Qed.
Lemma sv_four p x : EvES p x mod 4=0.
Proof.
 destruct (pow16_15 p) as [t [_ T]]. unfold EvES. rewrite T. lia.
Qed.
Lemma debt_four p : (1<=p)%nat -> Z.of_nat p mod 4=2 ->
 Z.of_N (absQ (6*LpN p-4) (dtsN p)) mod 4=0.
Proof.
 intros H E. rewrite absQ_k by lia. pose proof (qKv_k p H).
 unfold LN_ in *. pose proof (lp_one p H). lia.
Qed.
