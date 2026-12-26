From BusyCoq Require TM.
From L3 Require lin3e23_val2 lin3m2_rcfg lin3s6_kd.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3d25_window lin3e22_chk lin3e65_lock lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e72_ind lin3e74_c0 lin3e23_end lin3e78_seq lin3e76_res lin3s14_ltape lin3b2_rle lin3e63_step lin3e74_stk lin3e79_eng lin3e79_room lin3e25_far2.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition LOseq (n : nat) (Fb : N) : list run :=
  LOruns (S n) (seqL n) Fb (deb (lp (seqL n)) (lc (seqL n)) (lgA (seqL n)) (lgB (seqL n)) (kOf (seqL n))).
Lemma LOseq_den n Fb : den (LOseq n Fb) 0inf = LOd (S n) (seqL n) Fb.
Proof. apply LOruns_den. exact (deb_seq n). Qed.
Definition Fb1L (n : nat) : N :=
  Z.to_N (lin3e23_end.Fb1Z (lp (seqL n)) (lc (seqL n)) (KfL (lp (seqL n))) (S n + 2) (lgA (seqL n)) (lgB (seqL n))).
Definition gDeath (n : nat) (Fb0 : N) : N :=
  Z.to_N (gK (lp (seqL n)) (KfL (lp (seqL n))) (lin3e23_end.x0N (S n + 2)) Fb0 - 4 - lin3d25_window.UoN (P0K (S n + 2)) - lin3s6_kd.KdC (P0K (S n + 2))).
Definition xDeath (n : nat) (Fb0 : N) (X : list run) : lscfg :=
  deathX (deathL (S n + 2) (kOf (seqL n)) (LOseq n (Fb1L n))) (gDeath n Fb0) X.
Theorem start_xdeath_odd n Fb0 X : Nat.even n = true -> Good0 (S n) (seqL n) Fb0 -> (roomNeed n <= Z.of_N Fb0)%Z ->
  lin3e23_end.Start (lp (seqL n)) (map N.to_nat (lTkA (seqL n))) (Z.to_N (lin3e23_end.G0Z (lp (seqL n)) (KfL (lp (seqL n))) (S n + 2))) Fb0 (den X 0inf)
  -[tm]->+ sdenL (xDeath n Fb0 X).
Proof.
  intros He HG Hr.
  destruct (start_death_odd n Fb0 (den X 0inf) He (ex_intro _ X eq_refl) HG (room_all n Fb0 Hr)) as (g' & Eg & Run).
  unfold xDeath. rewrite deathX_den, deathL_den, LOseq_den.
  assert (E : N.to_nat (gDeath n Fb0) = g').
  { unfold gDeath. rewrite lin3d25_window.UoN_eq, lin3s6_kd.KdC_eq, lin3m2_rcfg.KdF_eq. lia. }
  rewrite E. exact Run.
Qed.
Definition x3 : lscfg := xDeath 0 lin3e23_val2.Fb00_e2 Xfar.
Theorem start_x3 :
  lin3e23_end.Start (lp (seqL 0)) (map N.to_nat (lTkA (seqL 0))) (Z.to_N (lin3e23_end.G0Z (lp (seqL 0)) (KfL (lp (seqL 0))) (0 + 1 + 2))) lin3e23_val2.Fb00_e2 (den Xfar 0inf)
  -[tm]->+ sdenL x3.
Proof. exact (start_xdeath_odd 0 _ Xfar eq_refl (proj2 (roomB_ok 0 _ room3)) (proj1 (roomB_ok 0 _ room3))). Qed.
