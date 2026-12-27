(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c3_to_d28_climb e22_to_e55_even e25_to_e74_c0 e55_to_e63_step e56_to_e57_ev e72_to_e76_stop.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e72_join.
Import lin3e70_step lin3e71_step lin3e72_ind.
Theorem prem_holds : LCIE_prem.
Proof. exact lin3e73_lke.LCIE_all. Qed.
Theorem stepE_closed m0 l : (2 <= m0)%nat -> Nat.even m0 = true -> RealL m0 l -> RealL (S m0) (nextE (S m0) l).
Proof. exact (stepE_all prem_holds m0 l). Qed.
Theorem memo_seq_closed n : RealL (S n) (seqL n).
Proof. exact (memo_seq prem_holds n). Qed.
End lin3e72_join.

Module lin3e74_stk.
Import lin3d26_debris lin3e23_body lin3e56_memo lin3e63_step lin3e72_ind lin3e72_join.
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
End lin3e74_stk.
