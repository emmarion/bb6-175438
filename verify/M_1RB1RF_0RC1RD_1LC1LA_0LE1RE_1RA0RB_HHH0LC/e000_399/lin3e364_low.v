From L3 Require lin3e0_fastphi.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e214_end lin3e115_entry lin3e89_climb lin3e92_inv lin3e362_place lin3e364_credit lin3e220_merge lin3e335_after lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fixed_low : fixed 6 4 1 mod 16777216=5327545.
Proof. vm_compute. reflexivity. Qed.
Lemma price_low : price10 6 1 mod 16777216=14889796.
Proof.
 unfold price10,remT. rewrite (KR_val 6 ltac:(lia)),<-lin3e0_fastphi.LpF_eq.
 vm_compute. reflexivity.
Qed.
Lemma bill_low : billM 6 (i8K 6 1) 3 mod 16777216=1495288.
Proof. rewrite <-fast_bill_eq by lia. vm_compute. reflexivity. Qed.
Lemma scale_term p a : (12<=p)%nat -> exists k, p4 p*a=16777216*k.
Proof.
 intro H. exists (p4 (p-12)*a).
 replace (p4 p) with (p4 (12+(p-12))) by (f_equal;lia).
 rewrite p4plus. change (p4 12) with 16777216. ring.
Qed.
