From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e84_seq lin3e121_ind.
Import ListNotations.
From L3 Require Import lin3e197_dash lin3e72_ind lin3e65_const lin3e112_cls lin3e72_join lin3e69_seq lin3e56_memo lin3e200_size lin3e201_law.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition t0 n := lp (seqL (S n)).
Lemma sizes n : 20<=t0 n /\ wide (P0K (S (S n)+2))=4*t0 n+7 /\
 PbS n (S (qE n))=front (t0 n).
Proof.
 destruct (facts n) as (_ & _ & M & Q).
 unfold t0,front,wide. rewrite lp_S in *.
 destruct (memo_seq_closed n) as (_ & H & J & _).
 pose proof (lev_pa (S n) (seqL n) ltac:(lia) H J).
 unfold aL in *. lia.
Qed.
