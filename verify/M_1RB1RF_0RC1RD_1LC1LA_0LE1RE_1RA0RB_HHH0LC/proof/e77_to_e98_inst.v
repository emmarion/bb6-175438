(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c4_to_e30_gen d18_to_d26_hand d25_to_s5_absorb d27_to_d36_late e0_to_e0_fastphi e15_to_e17_bval
 e17_to_e54_endl e19_to_e29_pass e21_to_e196_balance e22_aend_to_aend e22_to_e57_ev e25_to_e67_next e35_to_e702_origin e50_to_e54_e3end e56_to_e71_step
 e56_to_e84_odd e63_to_e72_lev e68_to_e70_alg e72_climb_to_climb e72_to_e76_num e74_to_e91_irr e77_to_e95_spec e83_to_e105_model e9_to_e16_pi r_to_t_count.
From L3 Require lin3e19_cert lin3e76_res lin3e95_wake.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e77_real.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d24_leftend lin3d26_debris lin3e21_chk lin3s7_blk lin3e23_body lin3e23_seq
 lin3e19_land lin3e65_lock lin3e35_kap lin3e55_off lin3e56_memo lin3e63_step lin3e55_chk lin3e76_gap lin3e76_res lin3e35_hcr lin3e36_res
 lin3e36_resK lin3e29_chain lin3e16_res lin3e21_res lin3e71_step lin3e50_sweep lin3e51_wakef lin3e58_eb lin3e77_end.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma stk_nil D : stk D = [] -> D = [].
Proof. unfold stk. intro H. destruct D as [|d D]; [reflexivity|]. cbn [map rev] in H. destruct (rev (map (fun x => x + 2) D)); discriminate. Qed.
Lemma WOv_fzB P X : 1 <= P -> lin3m2_ahalf.WOv (S P) *> X = fzB P X.
Proof. intro HP. unfold lin3m2_ahalf.WOv. rewrite Str_app_assoc, <- lin3b1_jump.rs_flat. exact (wov_fzB P X HP). Qed.
Lemma last_chunk ka nn : 3 <= ka -> fitsK ka nn ->
  rnd (Wk (P0K ka) (dK ka) (G0K ka) nn) = (blk (S (P0K ka)) (rk (P0K ka) (dK ka) (G0K ka) nn), false, true) /\
  rk (P0K ka) (dK ka) (G0K ka) nn < Lp (S (P0K ka)).
Proof.
  intros Hk Hfit. pose proof Hfit as [H1 _].
  destruct (lin3e21_chk.res_pair (P0K ka) (ka + 3) (ka + 3) (dK ka) (G0K ka) nn (nn - 1) (kcK ka) (reservoir_ok ka nn Hk Hfit) (nn - 1) (le_n _))
    as (_ & Ch & _).
  replace (S (nn - 1)) with nn in Ch by lia.
  destruct Ch as (Ha & Hr & _). split; assumption.
Qed.
#[local] Set Default Proof Using "All".
Section OddEnd.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis Ho : Nat.odd m0 = true.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation k := (kOf l).
Local Notation K := (KfL (lp l)).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation gAn := (Z.to_nat (lgA l)).
Local Notation gBn := (Z.to_nat (lgB l)).
Local Notation ka := (m0 + 2)%nat.
Local Notation nn := (kOf l - i0K (m0 + 2) - 1)%nat.
Local Notation Gs := (Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l))).
Local Notation Fbs := (lin3e74_ctr.finalFb m0 l).
Local Notation P0 := (P0K (m0 + 2)).
Local Notation rhoa := (rk (P0K (m0 + 2)) (dK (m0 + 2)) (G0K (m0 + 2)) (kOf l - i0K (m0 + 2) - 1)).
Local Notation na := (nk (P0K (m0 + 2)) (dK (m0 + 2)) (G0K (m0 + 2)) (kOf l - i0K (m0 + 2) - 1)).
Local Notation Wa := (Wk (P0K (m0 + 2)) (dK (m0 + 2)) (G0K (m0 + 2)) (kOf l - i0K (m0 + 2) - 1)).
Definition LbotO : side := ls 0inf (lin3d26_debris.dstk (map (mA p gAn gBn) (seq 0 k)) ++ KAc ++ lin3d24_leftend.KA).
Definition specO : option (rst * N) :=
  specSt (2 * p + 5) (wJs p K Gs Fbs) (Z.to_N (cntZ p K Gs Fbs)).
Theorem end_odd st cs Ktop W0 r0 g Z :
  specO = Some (st, cs) ->
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true -> (N.to_nat cs <= 3 * rhoa + na + 6)%nat ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + lin3m2_ahalf.cOv (S P0) + g)) *> Z ->
  lin3w_wipe.CHr (resN (LOd m0 l) [(na, Wa)]) Ktop W0 r0 -[tm]->+
  rden st LbotO ([S0]^^(3 * rhoa + na + 6 - N.to_nat cs) *> fzB P0 ([S0]^^g *> Z)).
Proof.
  intros HS HK HW Hc HZ. pose proof HR as (_ & HN & HL & _).
  destruct (fits_odd m0 l Hm HN HL Ho) as (FT & _).
  destruct (last_chunk ka nn ltac:(lia) FT) as [Ha Hr].
  unfold specO in HS.
  destruct (specSt_fam _ _ _ _ _ HS) as (_ & _ & _ & HD).
  destruct (stk (dg (wJs p K Gs Fbs))) as [|s K'] eqn:Es; [exfalso; exact (HD (stk_nil _ Es))|].
  pose proof (end_turn (S P0) Wa rhoa na (2 * p + 5) _ s K' _ st cs LbotO Ktop W0 r0 g Z HK HW Ha Hr Es HS Hc HZ) as X.
  rewrite (WOv_fzB P0) in X by (rewrite (P0K_real m0 l Hm HN HL); lia).
  unfold LOd, firstToks. rewrite Es. cbn [resN]. rewrite Z_N_nat in X. exact X.
Qed.
End OddEnd.
Section EvenEnd.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation k := (kOf l).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation ka := (m0 + 2)%nat.
Local Notation nn := (kOf l - i0K (m0 + 2))%nat.
Local Notation P0 := (P0K (m0 + 2)).
Local Notation rhoa := (rk (P0K (m0 + 2)) (dK (m0 + 2)) (G0K (m0 + 2)) (kOf l - i0K (m0 + 2))).
Local Notation na := (nk (P0K (m0 + 2)) (dK (m0 + 2)) (G0K (m0 + 2)) (kOf l - i0K (m0 + 2))).
Local Notation Wa := (Wk (P0K (m0 + 2)) (dK (m0 + 2)) (G0K (m0 + 2)) (kOf l - i0K (m0 + 2))).
Local Notation G1 := (lin3e76_res.counterG l).
Local Notation F2 := (lin3e76_res.counterF l).
Definition LbotE : side :=
  ls (LAZ p k (lgA l) (lgB l) KAc) [2; 3 + Z.to_nat (lin3e70_chk.mRE p (lc l) k (lgA l) (lgB l))]%nat.
Definition specE : option (rst * N) :=
  specSt (S (S p) + p + 3) (wJF (S (S p)) p G1 F2) (Z.to_N (cntF (S (S p)) p G1 F2)).
Local Opaque Z.to_nat N.to_nat Z.to_N lin3m2_ahalf.cOv lin3e35_kap.P0K.
Theorem end_even st cs Ktop W0 r0 g Z :
  specE = Some (st, cs) ->
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true -> (N.to_nat cs <= 3 * rhoa + na + 6)%nat ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + lin3m2_ahalf.cOv (S P0) + g)) *> Z ->
  lin3w_wipe.CHr (resN (LE l) [(na, Wa)]) Ktop W0 r0 -[tm]->+
  rden st LbotE ([S0]^^(3 * rhoa + na + 6 - N.to_nat cs) *> fzB P0 ([S0]^^g *> Z)).
Proof.
  intros HS HK HW Hc HZ. pose proof HR as (_ & HN & HL & _).
  destruct (fits_even m0 l Hm He HN HL) as (FT & _).
  destruct (last_chunk ka nn ltac:(lia) FT) as [Ha Hr].
  unfold specE in HS.
  destruct (specSt_fam _ _ _ _ _ HS) as (_ & _ & _ & HD).
  destruct (stk (dg (wJF (S (S p)) p G1 F2))) as [|s K'] eqn:Es; [exfalso; exact (HD (stk_nil _ Es))|].
  pose proof (end_turn (S P0) Wa rhoa na (S (S p) + p + 3) _ s K' _ st cs LbotE Ktop W0 r0 g Z HK HW Ha Hr Es HS Hc HZ) as X.
  rewrite (WOv_fzB P0) in X by (rewrite (P0K_real m0 l ltac:(lia) HN HL); lia).
  unfold LE, toksF. rewrite Es. cbn [resN]. rewrite Z_N_nat in X. exact X.
Qed.
Local Transparent Z.to_nat N.to_nat Z.to_N lin3m2_ahalf.cOv lin3e35_kap.P0K.
End EvenEnd.
#[local] Unset Default Proof Using.
Definition rkN (P : nat) (d G0 : N) (k : nat) : N := valW (lin3e21_res.Bk P d G0 k).
Definition nkN (P : nat) (d G0 : N) (k : nat) : N :=
  (3 + (3 * (lin3e21_pass.s0N P - (valW (lin3e21_res.wk P d G0 k) + lin3e19_land.offO P (lin3e19_can.hOf P (lin3e21_res.Yk P d G0 k)))) + 2))%N.
Definition gapEnd (ka nn : nat) (cs : N) : N := (3 * rkN (P0K ka) (dK ka) (G0K ka) nn + nkN (P0K ka) (dK ka) (G0K ka) nn + 6 - cs)%N.
Lemma gapEnd_nat ka nn cs :
  (3 * rk (P0K ka) (dK ka) (G0K ka) nn + nk (P0K ka) (dK ka) (G0K ka) nn + 6 - N.to_nat cs)%nat = N.to_nat (gapEnd ka nn cs).
Proof. unfold gapEnd, rkN, nkN, rk, nk. lia. Qed.
Lemma small_le4 (a b : nat) : (N.to_nat 4 <= 3 * a + b + 6)%nat.
Proof. lia. Qed.
End lin3e77_real.

Module lin3e95_odd.
Import lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_ddj lin3e23_seq lin3e65_const lin3e65_tp lin3e65_lock lin3e69_seq lin3e56_memo
 lin3e63_step lin3e74_ctr lin3e72_word lin3e72_climb lin3e69_stop lin3e76_odd lin3e29_chain lin3e71_step lin3e15_cross lin3e9_unit lin3e77_real
 lin3e95_spec.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Import lin3e19_head lin3e19_cert.
Lemma lastb_app u : forall v d, lastb d (u ++ v) = lastb (lastb d u) v.
Proof. induction u as [|x u IH]; intros v d; [reflexivity|]. cbn [app lastb]. apply IH. Qed.
Lemma shifted_CD n t :
  rpf fK 1 (rp pC pD n ++ t) = rp pA pC n ++ rpf fK 1 t /\
  lastb 1 (rp pC pD n ++ t) = lastb 1 t.
Proof.
  induction n as [|n [A B]]; [split; reflexivity|].
  cbn [rp lin3e35_wok.alt app rpf lastb plo phi_ mk]. rewrite A, B. split; reflexivity.
Qed.
Lemma w0_gdb z r : z <> pA -> gdb (z :: r) = true -> w0okB (z :: r) = true.
Proof.
  intros Z G. unfold w0okB. rewrite (proj2 (proj2 (gdb_ok _ G))). destruct z; try reflexivity; contradiction.
Qed.
(* The window loses one leading digit to the shift. Its remaining
   response then certifies every incoming bit and unseen prefix. *)
Lemma pass_return PE n Y h t cnt j :
  passWord n Y h t -> S n = PE -> length t = S j ->
  (4 * N.of_nat PE + 7 <= 4 ^ N.of_nat j)%N ->
  (forall d, lastb d t = 1) -> w0okB (W0of t) = true ->
  returnSpec PE h (lowW (Z.to_N Y) PE) cnt Y.
Proof.
  intros (T & B & W & H) <- L R D O.
  pose proof (lin3e17_abs.tchk_Tv _ _ T) as E. set (x := Z.to_N Y) in *.
  assert (A : lastb (plo h) (lowW x n) = 1).
  { destruct (lin3e19_can.lowW_hi (n - length t) (length t) x) as [u U].
    replace (n - length t + length t) with n in U by lia. rewrite U, W, lastb_app. apply D. }
  pose proof (okW_rpf fK (plo h) x n (length t) ltac:(lia)) as G. rewrite W in G.
  specialize (G O ltac:(rewrite L, pow4_S; lia)). rewrite rpf_split, A in G.
  rewrite <- E, H. apply spec_gen.
  - rewrite <- H. apply lin3r20_jumpc.NF_lowW.
  - rewrite lowW_length. reflexivity.
  - exact A.
  - exact (okW_okG _ G).
Qed.
#[local] Set Default Proof Using "All".
Section OddSpec.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis Ho : Nat.odd m0 = true.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation k := (kOf l).
Local Notation K := (KfL (lp l)).
Local Notation a := (aL m0).
Local Notation Gs := (Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l))).
Local Notation Fbs := (lin3e74_ctr.finalFb m0 l).
Local Notation P := (4 ^ Z.of_nat (lp l))%Z.
Local Notation E := (16 ^ Z.of_nat (kOf l))%Z.
Local Notation Y := (YsZ (lp l) (KfL (lp l)) (Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)))
                          (lin3e74_ctr.finalFb m0 l)).
Theorem Yodd_val :
  (15 * Y = 47040 * (P * P) - 167040 * (P * E) + 390 * P - 1044 * E + 1920 * a + 624)%Z.
Proof.
  pose proof HR as (_ & HN & HL & _). pose proof (kOf_ge2 m0 l Hm HN HL) as K2.
  destruct (FbK_val m0 l Hm HR) as [EFb F41].
  assert (EG : Gs = GsL p c gA gB (Nat.pred k)).
  { unfold GsL. replace (S (Nat.pred k)) with k by lia. reflexivity. }
  rewrite EG. exact (Yo_val m0 l Hm Ho HN HL Fbs EFb).
Qed.
Definition ZfO : list ps := rpu 0 (tl (wJs p K Gs Fbs)) ++ [pB].
Theorem spec_odd :
  specO m0 l = Some ((FO (2 * p + 5) tE, stOf (2 * p + 5) false (idx ZfO), Z.to_N (cntZ p K Gs Fbs) + 3), 4)%N /\
  okG ZfO /\ (1 <= idx ZfO)%N /\ length ZfO = 2 * p + 5 /\ NF ZfO /\
  (Ev ZfO = 2 * 4 ^ Z.of_nat (2 * p + 6) - 8 - 2 * Y)%Z /\
  lin3s7_blk.cellsW ZfO = lin3s7_blk.cellsW (wJs p K Gs Fbs).
Proof.
  pose proof HR as (_ & HN & HL & _).
  destruct (Yodd_word m0 l Hm Ho HN HL _ Yodd_val) as (r & Em & R).
  destruct (win_size m0 l Hm HN HL) as [W _].
  destruct (shifted_CD (S r) []) as [A B]. rewrite app_nil_r in A, B.
  assert (O : w0okB (W0of (oW r)) = true).
  { change (w0okB (pD :: pB :: rpf fK 1 (rp pC pD (S r))) = true). rewrite A.
    apply w0_gdb; [discriminate|]. cbn [gdb]. rewrite gdb_pair by reflexivity. reflexivity. }
  destruct (pass_return (2 * p + 5) _ _ _ _ (Z.to_N (cntZ p K Gs Fbs)) (m0 + 5)
              R ltac:(lia) ltac:(rewrite oW_len; lia) W (fun _ => B) O)
    as (X1 & X2 & X3 & X4 & X5 & X6 & X7).
  split; [exact X1|]. split; [exact X2|]. split; [exact X3|]. split; [exact X4|]. split; [exact X5|]. split.
  - cbn [phi_ plo Z.of_nat] in X6. unfold ZfO, wJs.
    replace (2 * p + 6)%nat with (S (2 * p + 5)) by (clear;lia). lia.
  - exact (proj1 (N.add_cancel_r _ _ 1) X7).
Qed.
End OddSpec.
End lin3e95_odd.

Module lin3e95_even.
Import Lia Individual62 ES_v3 lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_ddj lin3e23_seq lin3e65_const lin3e69_lci lin3e55_off
 List Arith NArith ZArith Bool lin3e56_memo lin3e63_step lin3e70_chk lin3e55_chk lin3e72_word lin3e72_climb lin3e69_stop lin3e76_num
 lin3e71_step lin3e15_cross lin3e9_unit lin3e77_real lin3e95_spec lin3e95_odd ListNotations.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Import lin3e19_head lin3e19_cert.
#[local] Set Default Proof Using "All".
Section EvenSpec.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation k := (kOf l).
Local Notation a := (aL m0).
Local Notation u := (4 ^ Z.of_nat (lp l - 1))%Z.
Local Notation Fk := (16 ^ Z.of_nat (kOf l - 1))%Z.
Local Notation G1 := (lin3e76_res.counterG l).
Local Notation F2 := (lin3e76_res.counterF l).
Local Notation Y := (YF (S (S (lp l))) (lp l) (lin3e76_res.counterG l) (lin3e76_res.counterF l)).
Theorem Yeven_val :
  (15 * Y = 61440 * (u * u) - 171048960 * (u * Fk) - 1382400 * (u * a) - 448800 * u - 1069056 * Fk - 6720 * a - 2184)%Z.
Proof.
  pose proof HR as (_ & HN & HL & _).
  destruct (h1_ok m0 l Hm He HN HL) as (_ & EFb & _).
  unfold lin3e76_res.counterF. cbv zeta. rewrite <- FbT_eq. exact (Y_val m0 l Hm He HN HL _ EFb).
Qed.
Definition ZfE : list ps := rpu 1 (tl (wJF (S (S p)) p G1 F2)) ++ [pB].
Theorem spec_even :
  specE l = Some ((FO (S (S p) + p + 3) tE, stOf (S (S p) + p + 3) true (idx ZfE),
                      Z.to_N (cntF (S (S p)) p G1 F2) + 3), 4)%N /\
  okG ZfE /\ (1 <= idx ZfE)%N /\ length ZfE = 2 * p + 5 /\ NF ZfE /\
  (Ev ZfE = 4 ^ Z.of_nat (2 * p + 6) - 8 - 2 * Y)%Z /\
  lin3s7_blk.cellsW ZfE = (lin3s7_blk.cellsW (wJF (S (S p)) p G1 F2) + 1)%N.
Proof.
  pose proof HR as (_ & HN & HL & _).
  destruct (Yeven_word m0 l Hm He HN HL _ Yeven_val) as (r & Em & R).
  destruct (win_size m0 l ltac:(lia) HN HL) as [W _].
  replace (2 * p + 5) with (S (S p) + p + 3) in W by lia.
  destruct (shifted_CD r [pB]) as [A B].
  assert (O : w0okB (W0of (yW r)) = true).
  { change (w0okB (pC :: pD :: pC :: pC :: rpf fK 1 (rp pC pD r ++ [pB])) = true). rewrite A.
    apply w0_gdb; [discriminate|]. cbn [gdb]. rewrite gdb_pair by reflexivity. reflexivity. }
  destruct (pass_return (S (S p) + p + 3) _ _ _ _ (Z.to_N (cntF (S (S p)) p G1 F2)) (m0 + 5)
              R ltac:(lia) ltac:(rewrite yW_len; lia) W (fun _ => B) O)
    as (X1 & X2 & X3 & X4 & X5 & X6 & X7).
  split; [exact X1|]. split; [exact X2|]. split; [exact X3|]. split; [etransitivity; [exact X4|lia]|]. split; [exact X5|]. split.
  - cbn [phi_ plo Z.of_nat] in X6. unfold ZfE, wJF.
    replace (2 * p + 6)%nat with (S (S (S p) + p + 3)) by (clear; lia). clear - X6. lia.
  - change (N.of_nat (phi_ pD)) with 0%N in X7. rewrite N.add_0_r in X7. exact X7.
Qed.
End EvenSpec.
End lin3e95_even.

Module lin3e95_end.
Import lin3s7_blk lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3e21_chk lin3e15_psi lin3e23_seq lin3e65_lock lin3e35_kap lin3e55_off lin3e56_memo
 lin3e63_step lin3e72_ind lin3e72_join lin3e55_chk lin3e76_num lin3e76_gap lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK lin3e29_chain
 lin3e16_res lin3e21_res lin3e71_step lin3e9_unit lin3e50_sweep lin3e51_wakef lin3e77_real lin3e95_odd lin3e95_even.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem last_chunk_nums ka nn : 3 <= ka -> fitsK ka nn ->
  let P := P0K ka in let d := dK ka in let G0 := G0K ka in
  (3 * Z.of_nat (rk P d G0 nn) = 2 * Z.of_N (GK ka (i0K ka + nn)) + kcK ka + 2 * Z.of_nat P + 2 /\
   2 * Z.of_nat (nk P d G0 nn) = 3 * Z.of_nat (rk P d G0 nn) - kpZ P (kcK ka))%Z.
Proof.
  intros Hk Hfit P d G0. pose proof Hfit as [H1 _].
  pose proof (reservoir_ok ka nn Hk Hfit) as HB. fold P d G0 in HB.
  destruct (res_pair _ _ _ _ _ _ _ _ HB (nn - 1) (le_n _)) as (_ & C2 & _).
  destruct HB as ((Range & Hm & _) & HR). replace (S (nn - 1)) with nn in C2 by lia.
  pose proof (res_rho P _ d G0 nn Range (kcK ka) nn (le_n _) (HR nn ltac:(lia))) as R2.
  pose proof (V0_K ka Hk) as EV. fold P in EV. rewrite EV in R2.
  assert (Eg : gk d G0 nn = GK ka (i0K ka + nn)) by (unfold d, G0, G0K; apply (gk_GK ka Hk)).
  rewrite Eg in R2. destruct C2 as (_ & _ & En2 & _).
  split; [(clear - G0 Hk P R2 d;lia) | exact En2].
Qed.
Theorem gapEnd_closed ka nn cs : 3 <= ka -> fitsK ka nn -> (cs <= 6)%N ->
  (gapEnd ka nn cs + cs = 3 * GK ka (i0K ka + nn) + 9 * N.of_nat (P0K ka) + 29)%N.
Proof.
  intros Hk Hfit Hcs. destruct (last_chunk_nums ka nn Hk Hfit) as [E1 E2]. unfold kpZ in E2.
  pose proof (gapEnd_nat ka nn cs) as EN.
  set (r := rk _ _ _ _) in *. set (n := nk _ _ _ _) in *. set (G := GK _ _) in *. set (g := gapEnd _ _ _) in *. set (kc := kcK ka) in *.
  clearbody r n G g kc. lia.
Qed.
Theorem end_odd_law m0 l Ktop W0 r0 g Z : 1 <= m0 -> Nat.odd m0 = true -> RealL m0 l ->
  let P0 := P0K (m0 + 2) in let nn := kOf l - i0K (m0 + 2) - 1 in
  let rhoa := rk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in let na := nk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in
  let Wa := Wk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + lin3m2_ahalf.cOv (S P0) + g)) *> Z ->
  lin3w_wipe.CHr (resN (LOd m0 l) [(na, Wa)]) Ktop W0 r0 -[tm]->+
  rden (FO (2 * lp l + 5) tE, stOf (2 * lp l + 5) false (idx (ZfO m0 l)),
        Z.to_N (cntZ (lp l) (KfL (lp l)) (Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)))
                     (lin3e74_ctr.finalFb m0 l)) + 3)%N
       (LbotO l) ([S0]^^(N.to_nat (gapEnd (m0 + 2) nn 4)) *> fzB P0 ([S0]^^g *> Z)).
Proof.
  intros Hm Ho HR P0 nn rhoa na Wa HK HW HZ.
  destruct (spec_odd m0 l Hm Ho HR) as (ES & _).
  pose proof (end_odd m0 l Hm Ho HR _ _ Ktop W0 r0 g Z ES HK HW (small_le4 _ _) HZ) as X.
  rewrite <- (gapEnd_nat (m0 + 2) nn 4). exact X.
Qed.
Theorem end_even_law m0 l Ktop W0 r0 g Z : 2 <= m0 -> Nat.even m0 = true -> RealL m0 l ->
  let P0 := P0K (m0 + 2) in let nn := kOf l - i0K (m0 + 2) in
  let rhoa := rk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in let na := nk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in
  let Wa := Wk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + lin3m2_ahalf.cOv (S P0) + g)) *> Z ->
  lin3w_wipe.CHr (resN (LE l) [(na, Wa)]) Ktop W0 r0 -[tm]->+
  rden (FO (S (S (lp l)) + lp l + 3) tE, stOf (S (S (lp l)) + lp l + 3) true (idx (ZfE l)),
        Z.to_N (cntF (S (S (lp l))) (lp l) (lin3e76_res.counterG l) (lin3e76_res.counterF l)) + 3)%N
       (LbotE l) ([S0]^^(N.to_nat (gapEnd (m0 + 2) nn 4)) *> fzB P0 ([S0]^^g *> Z)).
Proof.
  intros Hm He HR P0 nn rhoa na Wa HK HW HZ.
  destruct (spec_even m0 l Hm He HR) as (ES & _).
  pose proof (end_even m0 l Hm He HR _ _ Ktop W0 r0 g Z ES HK HW (small_le4 _ _) HZ) as X.
  rewrite <- (gapEnd_nat (m0 + 2) nn 4). exact X.
Qed.
Theorem gap_odd m0 l : 1 <= m0 -> Nat.odd m0 = true -> RealL m0 l ->
  (gapEnd (m0 + 2) (kOf l - i0K (m0 + 2) - 1) 4 = 3 * GK (m0 + 2) (kOf l - 1) + 18 * N.of_nat (lp l) + 52)%N.
Proof.
  intros Hm Ho HR. pose proof HR as (_ & HN & HL & _). destruct (fits_odd m0 l Hm HN HL Ho) as (FT & _ & EK).
  pose proof (gapEnd_closed (m0 + 2) _ 4%N ltac:(lia) FT ltac:(lia)) as E.
  rewrite (P0K_real m0 l Hm HN HL) in E.
  replace (i0K (m0 + 2) + (kOf l - i0K (m0 + 2) - 1)) with (kOf l - 1) in E by lia. lia.
Qed.
Theorem gap_even m0 l : 2 <= m0 -> Nat.even m0 = true -> RealL m0 l ->
  (gapEnd (m0 + 2) (kOf l - i0K (m0 + 2)) 4 = 3 * GK (m0 + 2) (kOf l) + 18 * N.of_nat (lp l) + 52)%N.
Proof.
  intros Hm He HR. pose proof HR as (_ & HN & HL & _). destruct (fits_even m0 l Hm He HN HL) as (FT & _ & EK & _).
  pose proof (gapEnd_closed (m0 + 2) _ 4%N ltac:(lia) FT ltac:(lia)) as E.
  rewrite (P0K_real m0 l ltac:(lia) HN HL) in E. rewrite EK in E. lia.
Qed.
Definition spec_seq_odd n (He : Nat.even n = true) :=
  spec_odd (S n) (seqL n) (le_n_S 0 n (Nat.le_0_l n)) (eq_trans (Nat.odd_succ n) He) (memo_seq_closed n).
Definition spec_seq_even n (Ho : Nat.odd n = true) :=
  spec_even (S n) (seqL n) (proj1 (n_ev n Ho)) (proj2 (n_ev n Ho)) (memo_seq_closed n).
End lin3e95_end.

Module lin3e109_cst.
Import lin3t_round lin3b1_jump lin3e16_child lin3e21_chk lin3r13_psi lin3e35_kap lin3e35_hcr lin3e36_res lin3e21_res lin3e36_resK lin3e83_law
 lin3e35_cst Znumtheory Zpow_facts lin3e95_end.
Local Open Scope Z_scope.
Section C.
Variables (ka nn : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hfit : fitsK ka nn.
Notation P0 := (P0K ka).
Notation rho := (rk P0 (dK ka) (G0K ka) nn).
Lemma cells_last : Z.of_nat (cellsF (FE (S P0) tE) rho) = kcK ka.
Proof.
  pose proof Hfit as [H1 _].
  destruct (lin3e21_chk.res_pair P0 (ka + 3) (ka + 3) (dK ka) (G0K ka) nn (nn - 1) (kcK ka) (reservoir_ok ka nn Hk Hfit) (nn - 1) (le_n _))
    as (_ & Ch & _).
  replace (S (nn - 1)) with nn in Ch by lia. destruct Ch as (_ & _ & _ & Ec).
  rewrite <- Ec. unfold lin3e16_child.cE. rewrite <- cellsFN_eq. unfold cellsFN. cbn [phiFN fst snd tlen tc length].
  rewrite Nat.add_0_r. reflexivity.
Qed.
Lemma cells_zero : Z.of_nat (cellsF (FE (S P0) tE) 0) = 7 * Z.of_nat P0 + 19.
Proof.
  pose proof (psiE_K ka Hk) as E. unfold lin3r13_psi.psi in E. change 0%N with (N.of_nat 0) in E. rewrite cellsFN_eq in E. lia.
Qed.
Lemma kc_le : kcK ka <= 7 * Z.of_nat P0 + 15.
Proof. unfold kcK. destruct (Nat.odd ka); lia. Qed.
Theorem used_last :
  Z.of_nat (usedF (FE (S P0) tE) rho rho + lin3m2_ahalf.cOv (S P0)) = 3 * Z.of_nat rho + 7 * Z.of_nat P0 + 19 - kcK ka.
Proof.
  rewrite (cOv_K ka Hk), Nat.add_0_r. unfold usedF. rewrite Nat.sub_diag.
  pose proof cells_last. pose proof cells_zero. pose proof kc_le. lia.
Qed.
Theorem used_last_GK :
  Z.of_nat (4 + (usedF (FE (S P0) tE) rho rho + lin3m2_ahalf.cOv (S P0))) = 2 * Z.of_N (GK ka (i0K ka + nn)) + 9 * Z.of_nat P0 + 25.
Proof.
  pose proof used_last as U. destruct (last_chunk_nums ka nn Hk Hfit) as [E _]. cbv zeta in E. lia.
Qed.
End C.
Definition gOf (ka nn : nat) : Z := tok1 ka (i0K ka + (nn - 2)) - 2 * Z.of_N (GK ka (i0K ka + nn)) - 9 * Z.of_nat (P0K ka) - 27.
Definition hOf (ka nn : nat) : Z := tokJ ka (i0K ka + (nn - 2)) 2 - 2.
Local Opaque Z.of_nat Z.to_nat N.to_nat N.of_nat Z.of_N lin3r13_psi.psi lin3m2_ahalf.cOv lin3e35_kap.P0K.
Lemma room_gOf ka nn : (3 <= ka)%nat -> fitsK ka nn -> 0 <= gOf ka nn ->
  tok1 ka (i0K ka + (nn - 2)) - 2 =
  Z.of_nat (4 + (usedF (FE (S (P0K ka)) tE) (rk (P0K ka) (dK ka) (G0K ka) nn) (rk (P0K ka) (dK ka) (G0K ka) nn) + lin3m2_ahalf.cOv (S (P0K ka)) + Z.to_nat (gOf ka nn))).
Proof.
  intros Hk Hfit Hg. pose proof (used_last_GK ka nn Hk Hfit) as U. unfold gOf in *. lia.
Qed.
Local Transparent Z.of_nat Z.to_nat N.to_nat N.of_nat Z.of_N lin3r13_psi.psi lin3m2_ahalf.cOv lin3e35_kap.P0K.
End lin3e109_cst.

Module lin3e98_inst.
Import lin3e65_const lin3e65_lock lin3e55_off lin3e23_seq lin3e56_memo lin3e63_step lin3e55_chk lin3e76_num lin3e36_res lin3e29_chain
 lin3e71_step lin3e95_even lin3e95_wake lin3e51_vseg lin3e51_wakef.
Local Open Scope Z_scope.
Definition VO (m0 : nat) (l : Lv) : Z :=
  16 * absIseg 0 (2 * lp l + 3) (Iw (lp l) (YsZ (lp l) (KfL (lp l)) (Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)))
     (lin3e74_ctr.finalFb m0 l)) (GK (m0 + 2) (kOf l - 1))) + 16.
Definition VE (m0 : nat) (l : Lv) : Z :=
  16 * absIseg 0 (2 * lp l + 3) (Iw (lp l) (YF (S (S (lp l))) (lp l) (lin3e76_res.counterG l) (lin3e76_res.counterF l))
     (GK (m0 + 2) (kOf l))) + 16.
End lin3e98_inst.
