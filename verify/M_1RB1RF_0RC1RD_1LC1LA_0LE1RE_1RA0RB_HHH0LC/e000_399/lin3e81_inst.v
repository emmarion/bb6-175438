From BusyCoq Require TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e65_lock.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e23_end lin3e23_val3 lin3b2_rle lin3s11_tape lin3s14_ltape lin3e79_room lin3e72_ind lin3e81_le lin3e74_rec lin3e63_step.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma setM_lp l a b : lp (setM l a b) = lp l.       Proof. reflexivity. Qed.
Lemma setM_lTkA l a b : lTkA (setM l a b) = lTkA l. Proof. reflexivity. Qed.
Lemma setM_kOf l a b : kOf (setM l a b) = kOf l.    Proof. reflexivity. Qed.
Definition x4 (X : list run) (Z : list titem) : lscfg := xDeathE 1 lin3e23_val3.Fb00_e3 X Z.
Theorem start_x4 X Z :
  lin3e23_end.Start (lp (seqL 1)) (map N.to_nat (lTkA (seqL 1))) (Z.to_N (lin3e23_end.G0Z (lp (seqL 1)) (KfL (lp (seqL 1))) (1 + 1 + 2)))
     lin3e23_val3.Fb00_e3 (den X (den (matI Z) 0inf))
  -[tm]->+ sdenL (x4 X Z).
Proof. exact (start_xdeath_even 1 _ X Z eq_refl (proj2 (roomB_ok 1 _ room4)) (proj1 (roomB_ok 1 _ room4))). Qed.
