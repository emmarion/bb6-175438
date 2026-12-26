From BusyCoq Require BB62 Helper TM.
From L3 Require lin3b2_sim lin3c9_glue lin3d31_death lin3m2_rcfg lin3s6_kd lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3d25_window lin3d26_debris lin3d31_child lin3e23_body lin3e23_seq lin3e25_body lin3e65_lock.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e72_ind lin3e74_c0 lin3e55_chk lin3e23_end lin3b2_rle lin3s3_ret lin3s11_tape lin3s14_ltape lin3e79_eng lin3e79_x3 lin3e76_res lin3e78_seq lin3e55_off lin3e76_stop lin3e79_room lin3e74_stk.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition firstRunsF (M q : nat) (G g : N) : list run :=
  match lin3k_phi.stk (dg (lin3e55_off.wJF M q G g)) with
  | s :: K' => stackN (map N.of_nat (lin3c9_glue.c7toks (lin3d31_child.keyE 0) s ++ (K' ++ [3%nat]))) ++ [(S0, 2); (S1, Z.to_N (lin3e55_off.cntF M q G g))]
  | [] => []
  end.
Lemma firstRunsF_den M q G g L : den (firstRunsF M q G g ++ L) 0inf = ls (den L 0inf) (lin3e55_off.toksF M q G g).
Proof.
  unfold firstRunsF, lin3e55_off.toksF. destruct (lin3k_phi.stk (dg (lin3e55_off.wJF M q G g))) as [|s K']; [reflexivity|].
  rewrite <- app_assoc, stackN_den, map_to_of. cbn [app]. rewrite base_den.
  rewrite Z_N_nat.
  replace (lin3c9_glue.c7toks (lin3d31_child.keyE 0) s ++ (K' ++ [3%nat]) ++ [0%nat; Z.to_nat (lin3e55_off.cntF M q G g)])
    with ((lin3c9_glue.c7toks (lin3d31_child.keyE 0) s ++ K' ++ [3%nat]) ++ [0%nat; Z.to_nat (lin3e55_off.cntF M q G g)])
    by (rewrite <- !app_assoc; reflexivity).
  symmetry. rewrite lin3s3_ret.ls_app3. reflexivity.
Qed.
Definition LEruns (l : Lv) (Fb : N) (Dk : list N) : list run :=
  firstRunsF (S (S (lp l))) (lp l) (G1F (lp l) (ost2 (oE l Fb))) (Fb2F (lp l) (ost3 (oE l Fb)))
  ++ stackN [2; 3 + Z.to_N (mRzF (lp l) (oe (oE l Fb)))] ++ stackN Dk ++ stackN (lTkA l) ++ KAR.
Lemma LEruns_den l Fb Dk :
  map N.to_nat Dk = lin3d26_debris.dstk (map (mA (lp l) (Z.to_nat (lgA l)) (Z.to_nat (lgB l))) (seq 0 (kOf l))) ->
  den (LEruns l Fb Dk) 0inf = LE l Fb.
Proof.
  intro HD. unfold LEruns, LE, lin3e55_chk.LAZ. rewrite firstRunsF_den. f_equal.
  rewrite stackN_den. f_equal.
  - rewrite stackN_den, stackN_den, KAR_den, <- !lin3s3_ret.ls_app3, HD, <- app_assoc. reflexivity.
  - generalize (mRzF (lp l) (oe (oE l Fb))). intro z. cbn [map]. change (N.to_nat 2) with 2%nat. do 2 f_equal. lia.
Qed.
Definition deathXZ (LL : list run) (g : N) (X : list run) (Z : list titem) : lscfg := (((C, LL, S1, deathR g X), Z), []).
Lemma deathXZ_den LL g X Z :
  sdenL (deathXZ LL g X Z) = lin3w_wipe.CHr (den LL 0inf) [] (repeat Tp 7) (lin3d31_death.DdE *> [S0]^^(N.to_nat g) *> den X (den (matI Z) 0inf)).
Proof.
  unfold deathXZ, deathR. rewrite sdenL_eq. unfold lin3w_wipe.CHr.
  change (repeat Tp 7) with (repeat Tp 7 ++ []). rewrite rs_repP. generalize (den (matI Z) 0inf). intro r.
  cbn [ls rs lin3s14_ltape.matL den].
  change (N.to_nat 8) with 8%nat. change (N.to_nat 6) with 6%nat. change (N.to_nat 1) with 1%nat. change (N.to_nat 7) with 7%nat.
  generalize (den X r). intro v. generalize (N.to_nat g). intro gg. generalize (den LL 0inf). intro w. reflexivity.
Qed.
Definition FbsL1 (n : nat) : N :=
  FbQ (lp (seqL n)) (lc (seqL n)) (KfL (lp (seqL n))) (S n + 2) (lgA (seqL n)) (lgB (seqL n)) 0 (Fb1L n) (kOf (seqL n)).
Definition LEseq (n : nat) : list run :=
  LEruns (seqL n) (FbsL1 n) (deb (lp (seqL n)) (lc (seqL n)) (lgA (seqL n)) (lgB (seqL n)) (kOf (seqL n))).
Lemma LEseq_den n : den (LEseq n) 0inf = LE (seqL n) (FbsL1 n).
Proof. exact (LEruns_den (seqL n) (FbsL1 n) _ (deb_seq n)). Qed.
Definition xDeathE (n : nat) (Fb0 : N) (X : list run) (Z : list titem) : lscfg :=
  deathXZ (deathL (S n + 2) (S (kOf (seqL n))) (LEseq n)) (gDeath n Fb0) X Z.
Theorem start_xdeath_even n Fb0 X Z : Nat.odd n = true -> Good0 (S n) (seqL n) Fb0 -> (roomNeed n <= Z.of_N Fb0)%Z ->
  lin3e23_end.Start (lp (seqL n)) (map N.to_nat (lTkA (seqL n))) (Z.to_N (lin3e23_end.G0Z (lp (seqL n)) (KfL (lp (seqL n))) (S n + 2))) Fb0 (den X (den (matI Z) 0inf))
  -[tm]->+ sdenL (xDeathE n Fb0 X Z).
Proof.
  intros Ho HG Hr.
  assert (HF : Fin (den X (den (matI Z) 0inf))) by (exists (X ++ matI Z); rewrite lin3b2_sim.den_app; reflexivity).
  destruct (start_death_even n Fb0 _ Ho HF HG (room_all n Fb0 Hr)) as (g' & Eg & Run).
  unfold xDeathE. rewrite deathXZ_den, deathL_den, LEseq_den.
  assert (E : N.to_nat (gDeath n Fb0) = g').
  { unfold gDeath. rewrite lin3d25_window.UoN_eq, lin3s6_kd.KdC_eq, lin3m2_rcfg.KdF_eq. lia. }
  rewrite E. exact Run.
Qed.
