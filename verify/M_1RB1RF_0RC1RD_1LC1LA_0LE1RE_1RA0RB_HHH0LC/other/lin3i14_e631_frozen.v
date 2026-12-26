From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e213_contact lin3e214_end lin3e240_guard.
Import ListNotations.
From L3 Require Import lin3e626_kind lin3i14_e626_kind lin3e242_exit lin3e242_limit lin3e242_fall lin3e249_fall lin3e249_guard lin3e249_room lin3e136_fs lin3e77_real lin3e197_span lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma occupied_B q p D B l :
 scales4 q (S p) -> (p4 q<=2*D /\ 2*D<3*p4 q)%Z -> ready q D B ->
 exists a,(Z.of_nat a=credit4 q (S p) D B /\ p4 (finalSize q (S p))<=Z.of_nat a)%Z /\
 point q D B l (suffix PlainB p) -[tm]->+ exit4 (finalSize q (S p)) l a 0 0inf.
Proof.
 intros A G H. set (e:=finalSize q (S p)).
 set (g:=Z.to_nat (32*p4 e)).
 destruct (through4 q (S p) D B g l 0inf A ltac:(unfold g,e;lia) G H)
   as (dst & Run & a & b & Y & _ & ->).
 rewrite zinf,WOv_fzB in Run by lia.
 unfold exit4,lin3e197_span.behind in Run. rewrite zinf in Run.
 exists a. exact (conj Y Run).
Qed.
Lemma occupied_V q p D B l :
 scales5 q (S p) -> (p4 q<=2*D /\ 2*D<3*p4 q)%Z -> ready q D B ->
 exists a,(2<=a)%N /\ Z.of_N a=token5 q (S p) D B /\
 point q D B l (suffix FrozenV p) -[tm]->+ overflow5 l (final5 (S p+q)) a.
Proof.
 intros A G H. apply overflowV;[exact A| |exact H].
 destruct A as [[U V] _]. pose proof (scale_square q ltac:(lia)).
 pose proof (base_range q). unfold within5,value. nia.
Qed.
