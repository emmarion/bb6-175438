From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3d26_debris lin3e23_body.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e72_ind lin3e72_join.
Local Open Scope Z_scope.
Section Stk.
Variable n : nat.
Local Notation l := (seqL n).
Local Notation p := (lp (seqL n)).
Local Notation k := (kOf (seqL n)).
Local Notation gAn := (Z.to_nat (lgA (seqL n))).
Local Notation gBn := (Z.to_nat (lgB (seqL n))).
Lemma deb_seq : map N.to_nat (deb p (lc l) (lgA l) (lgB l) k) = dstk (map (mA p gAn gBn) (seq 0 k)).
Proof.
  destruct (memo_seq_closed n) as (_ & (Hp & HgA & HgB & HC) & _).
  exact (deb_dstk p (lc l) (lgA l) (lgB l) Hp HgA HgB HC k (kStop_affL _ _ _ _)).
Qed.
End Stk.
