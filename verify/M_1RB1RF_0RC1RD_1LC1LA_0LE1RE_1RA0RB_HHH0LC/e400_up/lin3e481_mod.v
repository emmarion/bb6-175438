From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e213_train lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition adjust w := (p4 w*p4 w-1)/15.
Lemma adjust_ok w : 15*adjust w=p4 w*p4 w-1.
Proof.
 induction w as [|w IH];[reflexivity|].
 unfold adjust at 1. rewrite fourS.
 replace (4*p4 w*(4*p4 w)-1) with ((16*adjust w+1)*15)
   by (replace ((16*adjust w+1)*15) with (16*(15*adjust w)+15) by ring;rewrite IH;ring).
 rewrite Z.div_mul by lia. ring.
Qed.
Lemma drop_term p w a : (w<=p)%nat -> exists k, p4 p*a=p4 w*k.
Proof.
 intro H. exists (p4 (p-w)*a).
 replace (p4 p) with (p4 (w+(p-w))) by (f_equal;lia).
 rewrite p4plus. ring.
Qed.
