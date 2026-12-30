(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c2_to_c9_glue c4_to_e30_gen c7_to_e531_head d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e12_to_e12_place
 e19_to_e29_pass e21_to_e196_balance e22_to_e57_ev e25_to_e67_next e35_to_e702_origin e56_to_e84_odd e63_to_e72_lev e74_to_e91_irr e74_to_e96_ind e77_to_e98_inst r2_to_r6_sym.
From L3 Require Import lin3s9_blk.
From L3 Require lin3z09_reg lin3e19_can lin3s7_blk.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e25_far2.
Import lin3b2_rle.
Local Open Scope N_scope.
Definition Xfar : list run :=
  (S1, 7) :: [(S0, 1); (S1, 6)]^^3829 ++
  [(S0, 1); (S1, 15); (S0, 1); (S1, 3); (S0, 1); (S1, 9); (S0, 1); (S1, 6);
   (S0, 1); (S1, 3); (S0, 1); (S1, 3); (S0, 1); (S1, 7)].
End lin3e25_far2.

Module lin3e79_eng.
Import lin3r_round lin3k_phi lin3b1_jump lin3d26_debris lin3d27_death lin3d31_child lin3e13_turn lin3e22_chk lin3e23_body lin3e23_seq lin3e65_lock
 lin3e35_kap lin3e56_memo lin3e63_step lin3e76_res lin3e35_hcr lin3e36_res lin3e29_chain lin3e16_res lin3e21_res lin3e78_old lin3e77_real lin3b2_rle
 lin3s3_ret lin3s14_ltape.
Import lin3s7_blk lin3e19_can lin3e19_land lin3e21_pass.
Local Open Scope Z_scope. Local Open Scope N_scope.
Fixpoint dstkNN (Ms : list N) : list N := match Ms with [] => [] | m :: Ms' => dstkNN Ms' ++ [2; 3 + m] end.
(* Read the position from the base-four digits and their correction.
   T_rel says their sum is three times the position. *)
Definition valH (w : list ps) := lin3z09_reg.dv3 (TvF w + sD w).
Lemma valH_eq w : valH w = valW w.
Proof. unfold valH, TvF. rewrite lin3z09_reg.dv3_eq, rv_eq, <- Tv_ofdig4, <- T_rel, N.mul_comm. apply N.div_mul. discriminate. Qed.
Definition stackD d := rv (map (fun n => (n + 2)%nat) d).
Lemma stackD_eq d : stackD d = lin3k_phi.stk d.
Proof. apply rv_eq. Qed.
(* Only the comparison matters in 1 minus the quotient on naturals. *)
Definition hiL P Y := if Y <? 4 ^ N.of_nat (S P) then 1 else 0.
Lemma hiL_eq P Y : hiL P Y = hOf P Y.
Proof.
  unfold hiL, hOf. destruct (N.ltb_spec Y (4 ^ N.of_nat (S P))) as [H|H].
  - rewrite N.div_small by exact H. reflexivity.
  - pose proof (N.div_str_pos Y (4 ^ N.of_nat (S P))). pose proof (p4_pos (S P)). lia.
Qed.
Definition chunkRuns (P : nat) (C s g : N) : list run :=
  let Y := C - g in
  let w := lin3c7_cross.lowWL Y P in
  let h := hiL P Y in
  stackN (map N.of_nat (stackD (chD (chW (N.to_nat h) w)))) ++ [(S0, 2); (S1, (3 + (3 * (s - (valH w + offO P h)) + 2))%N)].
(* Carry the gap forward so each chunk updates it just once. *)
Fixpoint chunksRuns (P : nat) (C s d g : N) (cnt : nat) (L : list run) : list run :=
  match cnt with O => L | S c => chunkRuns P C s g ++ chunksRuns P C s d (16 * g + d) c L end.
(* Read the first word once for both the stack and the count. *)
Definition firstRuns (p : nat) (K : lin3e22_chk.lev) (G g : N) : list run :=
  let w := lin3c7_cross.lowWL (Z.to_N (lin3e29_chain.YsZ p K G g)) (2 * p + 5) in
  match stackD (dg w) with
  | s :: K' =>
    let toks := lin3c9_glue.c7toks (lin3d31_child.keyE 0) s ++ K' ++ [3%nat] in
    stackN (map N.of_nat toks) ++ [(S0, 2); (S1, Z.to_N (cntWord p G g w))]
  | [] => []
  end.
Lemma dstkNN_ok Ms : map N.to_nat (dstkNN Ms) = lin3d26_debris.dstk (map N.to_nat Ms).
Proof.
  induction Ms as [|m Ms IH]; [reflexivity|]. cbn [dstkNN lin3d26_debris.dstk map]. rewrite map_app, IH. cbn [map]. do 3 f_equal. lia.
Qed.
Lemma map_to_of (X : list nat) : map N.to_nat (map N.of_nat X) = X.
Proof. induction X as [|x X IH]; [reflexivity|]. cbn [map]. rewrite Nat2N.id, IH. reflexivity. Qed.
Lemma base_den n L : den ((S0, 2) :: (S1, n) :: L) 0inf = lin3r_round.base (den L 0inf) (N.to_nat n).
Proof. reflexivity. Qed.
Lemma chunksRuns_den ka cnt L : forall a,
  den (chunksRuns (P0K ka) (Cn (P0K ka)) (s0N (P0K ka)) (dK ka) (gk (dK ka) (GK ka 0) a) cnt L) 0inf =
    resN (den L 0inf) (map (chk ka) (seq a cnt)).
Proof.
  induction cnt as [|c IH]; intro a; [reflexivity|]. cbn [chunksRuns seq map].
  change (16 * gk (dK ka) (GK ka 0) a + dK ka) with (gk (dK ka) (GK ka 0) (S a)).
  unfold chunkRuns. cbv zeta. rewrite stackD_eq, hiL_eq, lin3c7_cross.lowWL_eq, valH_eq.
  rewrite <- app_assoc, stackN_den, map_to_of. cbn [app]. rewrite base_den, IH.
  cbn [resN chk]. unfold lin3e13_turn.resL. do 2 f_equal.
  unfold nk, wk, Yk. lia.
Qed.
Lemma firstRuns_den p K G g L : den (firstRuns p K G g ++ L) 0inf = ls (den L 0inf) (lin3e29_chain.firstToks p K G g).
Proof.
  unfold firstRuns, lin3e29_chain.firstToks. rewrite stackD_eq, lin3c7_cross.lowWL_eq.
  fold (lin3e29_chain.wJs p K G g). fold (lin3e29_chain.cntZ p K G g).
  destruct (lin3k_phi.stk (dg (lin3e29_chain.wJs p K G g))) as [|s K']; [reflexivity|].
  rewrite <- app_assoc, stackN_den, map_to_of. cbn [app]. rewrite base_den.
  rewrite Z_N_nat, (app_assoc _ _ [0%nat; Z.to_nat (lin3e29_chain.cntZ p K G g)]).
  symmetry. rewrite lin3s3_ret.ls_app3. reflexivity.
Qed.
Import lin3e76_res.
Definition GsL (l : Lv) : N := Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)).
Definition LOruns (m0 : nat) (l : Lv) (Dk : list N) : list run :=
  firstRuns (lp l) (KfL (lp l)) (GsL l) (lin3e74_ctr.finalFb m0 l) ++ stackN Dk ++ stackN (lTkA l) ++ KAR.
Lemma LOruns_den m0 l Dk :
  map N.to_nat Dk = lin3d26_debris.dstk (map (mA (lp l) (Z.to_nat (lgA l)) (Z.to_nat (lgB l))) (seq 0 (kOf l))) ->
  den (LOruns m0 l Dk) 0inf = LOd m0 l.
Proof.
  intro HD. unfold LOruns, LOd, lin3e55_chk.LAZ. rewrite firstRuns_den. f_equal.
  rewrite stackN_den, stackN_den, KAR_den, <- !lin3s3_ret.ls_app3, HD, <- app_assoc. reflexivity.
Qed.
Definition deathL (ka cnt : nat) (L : list run) : list run :=
  let P := P0K ka in
  stackN (dstkNN (lin3m2_rcfg.MdeathN P 2)) ++ chunksRuns P (Cn P) (s0N P) (dK ka) (GK ka 0) cnt L.
Lemma deathL_den ka cnt L :
  den (deathL ka cnt L) 0inf = ls (resN (den L 0inf) (map (chk ka) (seq 0 cnt))) (lin3d26_debris.dstk (lin3d27_death.Mdeath (P0K ka) 2)).
Proof.
  unfold deathL. cbv zeta. rewrite stackN_den, dstkNN_ok, (lin3m2_rcfg.MdeathN_eq (P0K ka) 2).
  f_equal. exact (chunksRuns_den ka cnt L 0).
Qed.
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
End lin3e79_eng.

Module lin3e79_x3.
Import lin3r_rules lin3d25_window lin3e22_chk lin3e65_lock lin3e35_kap lin3e56_memo lin3e72_ind lin3e74_c0 lin3e23_end lin3e78_seq lin3e76_res
 lin3s14_ltape lin3b2_rle lin3e63_step lin3e74_stk lin3e79_eng lin3e79_room lin3e25_far2.
Local Open Scope Z_scope. Local Open Scope N_scope.
Definition LOseq (n : nat) : list run :=
  LOruns (S n) (seqL n) (deb (lp (seqL n)) (lc (seqL n)) (lgA (seqL n)) (lgB (seqL n)) (kOf (seqL n))).
Lemma LOseq_den n : den (LOseq n) 0inf = LOd (S n) (seqL n).
Proof. apply LOruns_den. exact (deb_seq n). Qed.
Definition gDeath (n : nat) (Fb0 : N) : N :=
  Z.to_N (gK (lp (seqL n)) (KfL (lp (seqL n))) (lin3e23_end.x0N (S n + 2)) Fb0 - 4 - lin3d25_window.UoN (P0K (S n + 2)) - lin3s6_kd.KdC (P0K (S n + 2))).
Definition xDeath (n : nat) (Fb0 : N) (X : list run) : lscfg :=
  deathX (deathL (S n + 2) (kOf (seqL n)) (LOseq n)) (gDeath n Fb0) X.
Theorem start_xdeath_odd n Fb0 X : Nat.even n = true -> Good0 (S n) (seqL n) Fb0 -> (roomNeed n <= Z.of_N Fb0)%Z ->
  lin3e23_end.Start (lp (seqL n)) (map N.to_nat (lTkA (seqL n))) (Z.to_N (lin3e23_end.G0Z (lp (seqL n)) (KfL (lp (seqL n))) (S n + 2))) Fb0 (den X 0inf)
  -[tm]->+ sdenL (xDeath n Fb0 X).
Proof.
  intros He HG Hr.
  destruct (lin3e96_ind.start_death n Fb0 (den X 0inf) (ex_intro _ X eq_refl) HG (room_all n Fb0 Hr)) as (g' & Eg & Run).
  unfold lin3e96_ind.DthAt, lin3e96_ind.Lres in Run. rewrite He in Run.
  unfold xDeath. rewrite deathX_den, deathL_den, LOseq_den.
  assert (E : N.to_nat (gDeath n Fb0) = g').
  { unfold lin3e91_chain.gfar in Eg. unfold gDeath. rewrite lin3d25_window.UoN_eq, lin3s6_kd.KdC_eq, lin3m2_rcfg.KdF_eq. lia. }
  rewrite E. exact Run.
Qed.
Definition x3 : lscfg := xDeath 0 lin3e23_val2.Fb00_e2 Xfar.
Theorem start_x3 :
  lin3e23_end.Start (lp (seqL 0)) (map N.to_nat (lTkA (seqL 0))) (Z.to_N (lin3e23_end.G0Z (lp (seqL 0)) (KfL (lp (seqL 0))) (0 + 1 + 2))) lin3e23_val2.Fb00_e2 (den Xfar 0inf)
  -[tm]->+ sdenL x3.
Proof. exact (start_xdeath_odd 0 _ Xfar eq_refl (proj2 (roomB_ok 0 _ room3)) (proj1 (roomB_ok 0 _ room3))). Qed.
End lin3e79_x3.
