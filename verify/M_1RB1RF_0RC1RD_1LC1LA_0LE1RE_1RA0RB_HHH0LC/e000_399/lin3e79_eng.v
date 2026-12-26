From BusyCoq Require BB62 Helper.
From L3 Require lin3c9_glue lin3d31_death lin3s11_tape lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3k_phi lin3b1_jump lin3d26_debris lin3d27_death lin3d31_child lin3e13_turn lin3e22_chk lin3e23_body lin3e23_seq lin3e65_lock lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e76_res lin3e35_hcr lin3e36_res lin3e29_chain lin3e16_res lin3e21_res lin3e78_old lin3e77_real lin3b2_rle lin3s3_ret lin3s14_ltape.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint MdeathN (q : nat) (n : N) : list N :=
  match q with
  | O => []
  | S O => [3 + (3 * (2 * LpN 1 - 2) + n)]
  | S (S p as q') => (3 + (3 * (2 * LpN q - 2) + n)) :: MdeathN q' 2
  end.
Fixpoint dstkNN (Ms : list N) : list N := match Ms with [] => [] | m :: Ms' => dstkNN Ms' ++ [2; 3 + m] end.
Definition chunkRuns (ka i : nat) : list run :=
  stackN (map N.of_nat (lin3e13_turn.chK (Wk (P0K ka) (dK ka) (GK ka 0) i))) ++ [(S0, 2); (S1, lin3e77_real.nkN (P0K ka) (dK ka) (GK ka 0) i)].
Fixpoint chunksRuns (ka a cnt : nat) (L : list run) : list run :=
  match cnt with O => L | S c => chunkRuns ka a ++ chunksRuns ka (S a) c L end.
Definition firstRuns (p : nat) (K : lev) (G g : N) : list run :=
  match lin3k_phi.stk (dg (lin3e29_chain.wJs p K G g)) with
  | s :: K' => stackN (map N.of_nat (lin3c9_glue.c7toks (lin3d31_child.keyE 0) s ++ (K' ++ [3%nat]))) ++ [(S0, 2); (S1, Z.to_N (lin3e29_chain.cntZ p K G g))]
  | [] => []
  end.
Lemma MdeathN_ok q : forall n, map N.to_nat (MdeathN q n) = lin3d27_death.Mdeath q (N.to_nat n).
Proof.
  induction q as [|q IH]; intro n; [reflexivity|]. destruct q as [|p].
  - cbn [MdeathN lin3d27_death.Mdeath map]. f_equal. rewrite (LpN_eq 1). lia.
  - change (MdeathN (S (S p)) n) with ((3 + (3 * (2 * LpN (S (S p)) - 2) + n)) :: MdeathN (S p) 2).
    change (lin3d27_death.Mdeath (S (S p)) (N.to_nat n)) with ((3 + (3 * (2 * Lp (S (S p)) - 2) + N.to_nat n))%nat :: lin3d27_death.Mdeath (S p) 2).
    cbn [map]. rewrite (IH 2). f_equal. rewrite (LpN_eq (S (S p))). lia.
Qed.
Lemma dstkNN_ok Ms : map N.to_nat (dstkNN Ms) = lin3d26_debris.dstk (map N.to_nat Ms).
Proof.
  induction Ms as [|m Ms IH]; [reflexivity|]. cbn [dstkNN lin3d26_debris.dstk map]. rewrite map_app, IH. cbn [map]. do 3 f_equal. lia.
Qed.
Lemma map_to_of (X : list nat) : map N.to_nat (map N.of_nat X) = X.
Proof. induction X as [|x X IH]; [reflexivity|]. cbn [map]. rewrite Nat2N.id, IH. reflexivity. Qed.
Lemma base_den n L : den ((S0, 2) :: (S1, n) :: L) 0inf = lin3r_round.base (den L 0inf) (N.to_nat n).
Proof. reflexivity. Qed.
Lemma chunkRuns_den ka i L : den (chunkRuns ka i ++ L) 0inf = lin3e13_turn.resL (den L 0inf) (fst (chk ka i)) (snd (chk ka i)).
Proof.
  unfold chunkRuns. rewrite <- app_assoc, stackN_den, map_to_of. cbn [app]. rewrite base_den.
  unfold lin3e13_turn.resL, chk. cbn [fst snd]. do 2 f_equal. unfold nk, lin3e77_real.nkN. lia.
Qed.
Lemma chunksRuns_den ka cnt L : forall a, den (chunksRuns ka a cnt L) 0inf = resN (den L 0inf) (map (chk ka) (seq a cnt)).
Proof.
  induction cnt as [|c IH]; intro a; [reflexivity|]. cbn [chunksRuns seq map]. rewrite chunkRuns_den, IH.
  destruct (chk ka a) as [n W]. reflexivity.
Qed.
Lemma firstRuns_den p K G g L : den (firstRuns p K G g ++ L) 0inf = ls (den L 0inf) (lin3e29_chain.firstToks p K G g).
Proof.
  unfold firstRuns, lin3e29_chain.firstToks. destruct (lin3k_phi.stk (dg (lin3e29_chain.wJs p K G g))) as [|s K']; [reflexivity|].
  rewrite <- app_assoc, stackN_den, map_to_of. cbn [app]. rewrite base_den.
  rewrite Z_N_nat.
  replace (lin3c9_glue.c7toks (lin3d31_child.keyE 0) s ++ (K' ++ [3%nat]) ++ [0%nat; Z.to_nat (lin3e29_chain.cntZ p K G g)])
    with ((lin3c9_glue.c7toks (lin3d31_child.keyE 0) s ++ K' ++ [3%nat]) ++ [0%nat; Z.to_nat (lin3e29_chain.cntZ p K G g)])
    by (rewrite <- !app_assoc; reflexivity).
  symmetry. rewrite lin3s3_ret.ls_app3. reflexivity.
Qed.
From L3 Require Import lin3e76_res lin3s14_ltape.
Definition GsL (l : Lv) : N := Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)).
Definition FbsL (m0 : nat) (l : Lv) (Fb : N) : N := FbQ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l) 0 Fb (kOf l).
Definition LOruns (m0 : nat) (l : Lv) (Fb : N) (Dk : list N) : list run :=
  firstRuns (lp l) (KfL (lp l)) (GsL l) (FbsL m0 l Fb) ++ stackN Dk ++ stackN (lTkA l) ++ KAR.
Lemma LOruns_den m0 l Fb Dk :
  map N.to_nat Dk = lin3d26_debris.dstk (map (mA (lp l) (Z.to_nat (lgA l)) (Z.to_nat (lgB l))) (seq 0 (kOf l))) ->
  den (LOruns m0 l Fb Dk) 0inf = LOd m0 l Fb.
Proof.
  intro HD. unfold LOruns, LOd, LO. rewrite firstRuns_den. f_equal.
  rewrite stackN_den, stackN_den, KAR_den, <- !lin3s3_ret.ls_app3, HD, <- app_assoc. reflexivity.
Qed.
Definition deathL (ka cnt : nat) (L : list run) : list run := stackN (dstkNN (MdeathN (P0K ka) 2)) ++ chunksRuns ka 0 cnt L.
Lemma deathL_den ka cnt L :
  den (deathL ka cnt L) 0inf = ls (resN (den L 0inf) (map (chk ka) (seq 0 cnt))) (lin3d26_debris.dstk (lin3d27_death.Mdeath (P0K ka) 2)).
Proof. unfold deathL. rewrite stackN_den, dstkNN_ok, (MdeathN_ok (P0K ka) 2), chunksRuns_den. reflexivity. Qed.
Definition deathR (g : N) (X : list run) : list run := (S0, 8) :: (S1, 6) :: (S0, 1) :: (S1, 7) :: (S0, g) :: X.
Definition deathX (LL : list run) (g : N) (X : list run) : lscfg := (((C, LL, S1, deathR g X), []), []).
Lemma deathX_den LL g X :
  sdenL (deathX LL g X) = lin3w_wipe.CHr (den LL 0inf) [] (repeat Tp 7) (lin3d31_death.DdE *> [S0]^^(N.to_nat g) *> den X 0inf).
Proof.
  unfold deathX, deathR. rewrite sdenL_eq. unfold lin3w_wipe.CHr.
  change (repeat Tp 7) with (repeat Tp 7 ++ []). rewrite rs_repP. cbn [ls rs lin3s14_ltape.matL lin3s11_tape.matI den].
  change (N.to_nat 8) with 8%nat. change (N.to_nat 6) with 6%nat. change (N.to_nat 1) with 1%nat. change (N.to_nat 7) with 7%nat.
  reflexivity.
Qed.
