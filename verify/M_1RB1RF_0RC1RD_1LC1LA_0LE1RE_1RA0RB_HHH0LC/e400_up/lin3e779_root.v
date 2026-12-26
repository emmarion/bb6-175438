From Coq Require Import List ZArith NArith Arith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e614_lift lin3e615_edit lin3e555_age lin3e514_deficit.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma resume_paid k h z v :
 resumeAt k h z -> List.tl z<>[] ->
 resumeAt k h (paidRows v z) /\ List.tl (paidRows v z)=paidRows v (List.tl z).
Proof.
 intros ((rs & G & a & b & t & -> & B) & S0 & H) N.
 change (t<>[]) in N. rewrite paid_cons by exact N. split;[|reflexivity].
 split;[|exact (conj S0 H)]. exists rs,G,a,b,(paidRows v t). exact (conj eq_refl B).
Qed.
From L3 Require Import lin3e617_path lin3e520_gaps.
Local Open Scope nat_scope.
Definition ageReady k h D C g w :=
 S h=clockAt D 1 /\ forall y,
 resumeAt k (S h) (paidRows y w) /\
 callers D (upstairs k) (ageBase k) (List.tl (paidRows y w)) C g 1
    (lin3e520_gaps.fresh (y+2)).
