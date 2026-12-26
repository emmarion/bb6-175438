From L3 Require lin3s6_kd.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3d25_window lin3e22_chk lin3e23_seq lin3e65_lock lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e23_end lin3b2_rle lin3s11_tape lin3s14_ltape lin3e79_eng lin3e79_x3 lin3e72_ind lin3e81_le lin3e63_step.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Definition Fb1G (m0 : nat) (l : Lv) : N := Z.to_N (lin3e23_end.Fb1Z (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l)).
Definition gDeathG (m0 : nat) (l : Lv) (Fb0 : N) : N :=
  Z.to_N (gK (lp l) (KfL (lp l)) (lin3e23_end.x0N (m0 + 2)) Fb0 - 4 - lin3d25_window.UoN (P0K (m0 + 2)) - lin3s6_kd.KdC (P0K (m0 + 2))).
Definition debG (l : Lv) : list N := deb (lp l) (lc l) (lgA l) (lgB l) (kOf l).
Definition FbsG (m0 : nat) (l : Lv) : N := FbQ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l) 0 (Fb1G m0 l) (kOf l).
Definition LEseqG (m0 : nat) (l : Lv) : list run := LEruns l (FbsG m0 l) (debG l).
Definition xDeathEG (m0 : nat) (l : Lv) (Fb0 : N) (X : list run) (Z : list titem) : lscfg :=
  deathXZ (deathL (m0 + 2) (S (kOf l)) (LEseqG m0 l)) (gDeathG m0 l Fb0) X Z.
Lemma LEseqG_eq n : LEseqG (S n) (seqL n) = LEseq n.
Proof. unfold LEseqG, LEseq, FbsG, FbsL1, Fb1G, Fb1L, debG. reflexivity. Qed.
Lemma gDeathG_eq n Fb0 : gDeathG (S n) (seqL n) Fb0 = gDeath n Fb0.
Proof. unfold gDeathG, gDeath. reflexivity. Qed.
Lemma xDeathEG_eq n Fb0 X Z : xDeathEG (S n) (seqL n) Fb0 X Z = xDeathE n Fb0 X Z.
Proof. unfold xDeathEG, xDeathE. rewrite LEseqG_eq, gDeathG_eq. reflexivity. Qed.
