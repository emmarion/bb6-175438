(* 4 former files, each a module of its old name. *)
From L3 Require lin3e15_psi lin3e15_ucls lin3e9_inv.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk b2_to_s4_sim c1_to_s8_bor d25_to_s5_absorb d27_to_s14_ffast e0_to_e0_fastphi e1b_to_e1b_sim8 e9_to_e16_pi
 m3_to_s6_dd r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3s11_frame.
Import lin3s6_dd lin3s14_ltape lin3r_rules lin3r_round.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3e0_sim7 lin3s10_lm lin3s11_tape.
Lemma pushn_app b n R X : R <> [] -> pushn b n (R ++ X) = pushn b n R ++ X.
Proof.
  intro HR. destruct n as [|p]; [reflexivity|]. destruct R as [|[b' k] R]; [congruence|].
  cbn [app pushn pushAt]. destruct (sym_eqb b b'); reflexivity.
Qed.
Definition parse7R (RR : list run) : option (list nat * tailT * list run) :=
  match RR with
  | (S0, a) :: R1 => if (1 <=? a)%N then parse_go7 ((S0, a - 1)%N :: R1) [] else None
  | _ => None
  end.
Lemma display_app c X Y :
  denote (appR (appL c X) Y) = denoteAt c (den X 0inf) (den Y 0inf).
Proof. destruct c as [[[q LL] s] RR]. cbn [appR appL denoteAt]. rewrite denote_eq, !den_app. reflexivity. Qed.
(* The ends of an exposed register have already been read. Any two
   continuations can be restored directly in the tape it denotes. *)
Lemma readV_frame c v X Y : mklmv c = Some v ->
  denote (appR (appL c X) Y) =
    cfgR (den (vL0 v ++ X) 0inf) (N.to_nat (vn v)) (vX v) (tc (vT v) *> den (vR v ++ Y) 0inf).
Proof. intro H. rewrite display_app, (mklmv_den _ _ _ _ H), !den_app. reflexivity. Qed.
Lemma lm_out_app L0 n X T R2 Y : appR (lm_out L0 n X T R2) Y = lm_out L0 n X T (R2 ++ Y).
Proof. unfold lm_out. cbn [appR]. rewrite app_assoc. reflexivity. Qed.
Definition len2 (R : list run) : bool := match R with _ :: _ :: _ => true | _ => false end.
End lin3s11_frame.

Module lin3e11_left.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_sim.
Lemma LB_ev a b k : LB a b k -> a -[tm]->* b.
Proof. intros (t & _ & R). apply multistep_evstep_iff. exists t. exact R. Qed.
Lemma phiW_O q s : fst (lin3e1b_fastphi2.phiFNW2 (FO q t1) s) = phiO q (N.to_nat s).
Proof.
  rewrite lin3e1b_fastphi2.phiFNW2_eq. pose proof (phiFN_eq (FO q t1) (N.to_nat s)) as E.
  rewrite N2Nat.id in E. rewrite E. reflexivity.
Qed.
End lin3e11_left.

Module lin3s17_cross.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s10_lm lin3s11_tape lin3s11_frame lin3s14_ltape lin3e11_left.
Local Open Scope N_scope.
Definition crossRes : Type := (nat * list run * N * N * N * list run)%type.
Definition canonArrS (x : lscfg) : option (nat * N * N * N * list run * list run * list titem) :=
  match x with
  | ((c, Z), []) =>
    match mklmv c with
    | Some v =>
      match vdec v, vR v with
      | Some (FO q t1, s), (S0, G) :: Rt =>
        if (tail_eqb (vT v) t1 && list_nat_eqb (vDg v) (fst (lin3e1b_fastphi2.phiFNW2 (FO q t1) s)))%bool
        then Some (q, s, vn v, G, vL0 v, Rt, Z) else None
      | _, _ => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma canonArrS_den x q s n G L0 Rt Z : canonArrS x = Some (q, s, n, G, L0, Rt, Z) ->
  sdenL x = cfgR (den L0 0inf) (N.to_nat n) (enc (phiO q (N.to_nat s)))
                 (tc t1 *> [S0]^^(N.to_nat G) *> den Rt (den (matI Z) 0inf)).
Proof.
  unfold canonArrS. destruct x as [[c Z0] ZL]. destruct ZL as [|zl ZL]; [|discriminate].
  destruct (mklmv c) as [v|] eqn:E; [|discriminate].
  pose proof (readV_frame _ _ [] (matI Z0) E) as D. rewrite app_nil_r in D.
  destruct v as [n0 L00 Dg T R']. unfold vX, vdec in *. cbn [vR vT vDg vn vL0] in *.
  destruct (decodeW Dg T) as [[[P0 T0|P0 T0|P0|P0] s0]|]; try discriminate.
  destruct T0; try discriminate. destruct R' as [|[[] G0] R0]; try discriminate.
  destruct (tail_eqb T t1 && _)%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [ET ED]. apply tail_eqb_eq in ET. apply list_nat_eqb_eq in ED. subst T.
  intro H. injection H as <- <- <- <- <- <- <-.
  cbn [sdenL sden matL]. rewrite D, ED, phiW_O. cbn [app den]. rewrite den_app. reflexivity.
Qed.
Definition outCfg (P : nat) (L : list run) (s n G : N) (R : list run) (Z : list titem) : lscfg :=
  ((lm_out L n (enc (fst (lin3e1b_fastphi2.phiFNW2 (FO (S P) t1) s))) t1 ((S0, G) :: R), Z), []).
Lemma outCfg_den P L s n G R Z :
  sdenL (outCfg P L s n G R Z) =
  cfgR (den L 0inf) (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> den R (den (matI Z) 0inf)).
Proof.
  unfold outCfg. rewrite sdenL_nil. cbn [sden]. rewrite lm_out_app, lm_out_den, phiW_O. cbn [app den].
  rewrite den_app. reflexivity.
Qed.
End lin3s17_cross.

Module lin3s17_fast.
Import lin3r_rules lin3t_round lin3b1_jump lin3b2_rle lin3s7_blk lin3e9_unit lin3e9_inv lin3e15_psi lin3e15_ucls.
Local Open Scope N_scope.
Definition idxF (E : Z) (cu cv : N) (len : nat) : N := Z.to_N (E + Z.of_N (cu + cv) + 2 * Z.of_nat len) / 3.
Lemma idxF_ok w E cu cv : okG w -> Ev w = E -> cellsW w = cu + cv -> idx w = idxF E cu cv (length w).
Proof.
  intros Hok HE Hc. destruct (okG_blk w Hok) as (Hf & _).
  pose proof (idx3 w Hf) as H3. rewrite HE, Hc in H3. unfold idxF. rewrite <- H3.
  replace (Z.to_N (3 * Z.of_N (idx w))) with (idx w * 3) by lia.
  rewrite N.div_mul by lia. reflexivity.
Qed.
Definition YhOf (A : Z) (P : nat) (r : N) (hb : bool) : Z :=
  (A - 4 * Z.of_N (r / 4) - (if hb then 4 ^ Z.of_nat (S P) else 0))%Z.
Definition exSf (c : ucl) (P : nat) (Yh : Z) (cu : N) (hb : bool) : N :=
  stOf (S P) hb (idxF (4 * Yh + uAl c) cu (cellsW (uvo c)) (S P)).
Definition exNf (c : ucl) (P : nat) (Yh : Z) (cu : N) (hb : bool) : N :=
  3 * (scN P - stOf P hb (idxF Yh cu (cellsW (uvi c)) P)) + 2 + udc c.
Lemma exit_fast c P r u hb : uOK c = true -> LandW c P r u hb ->
  exSG c P u hb = exSf c P (YhOf (AP P) P r hb) (cellsW u) hb /\
  exNG c P u hb = exNf c P (YhOf (AP P) P r hb) (cellsW u) hb.
Proof.
  intros Hok (Hm4 & Hlo & Hnu & Hlen & Hk1 & Hk2 & HY).
  unfold uOK in Hok.
  apply andb_prop in Hok as [Hk0 _]. apply andb_prop in Hk0 as [Hk0 _]. apply andb_prop in Hk0 as [Hk0 _].
  apply andb_prop in Hk0 as [Hk0 _]. apply andb_prop in Hk0 as [_ Hl2]. apply Nat.eqb_eq in Hl2.
  assert (EY : Ev (u ++ uvi c) = YhOf (AP P) P r hb).
  { unfold YhOf. unfold Y1 in HY. destruct hb; lia. }
  assert (Elo : length (u ++ uvo c) = S P) by (rewrite length_app in *; lia).
  assert (EV : Ev (u ++ uvo c) = (4 * YhOf (AP P) P r hb + uAl c)%Z).
  { rewrite <- EY. rewrite !(Ev_app u _ Hnu). unfold uAl. rewrite Hl2, Nat2Z.inj_succ, Z.pow_succ_r by lia. lia. }
  unfold exSG, exNG, slG, exSf, exNf.
  rewrite (idxF_ok (u ++ uvo c) _ (cellsW u) (cellsW (uvo c)) Hk2 EV (cellsW_app _ _)), Elo.
  rewrite (idxF_ok (u ++ uvi c) _ (cellsW u) (cellsW (uvi c)) Hk1 EY (cellsW_app _ _)), Hlen.
  split; reflexivity.
Qed.
Definition kapF (P : nat) : N := cellsW (lin3e1b_fastphi2.blkW2 P (lin3e0_fastphi.LpF P - 3)).
Lemma kapF_eq P : kapF P = kap P.
Proof. unfold kapF, kap. rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_eq, lin3e0_fastphi.LpF_eq. reflexivity. Qed.
Definition APf (P : nat) : Z := (6 * Z.of_N (lin3e0_fastphi.LpF P) - 8 - 2 * Z.of_nat P - Z.of_N (kapF P))%Z.
Lemma APf_eq P : (1 <= P)%nat -> APf P = AP P.
Proof. intro HP. unfold APf. rewrite lin3e0_fastphi.LpF_eq, kapF_eq, (AP_closed P HP). reflexivity. Qed.
Definition KUf (P : nat) : Z := (24 * Z.of_N (lin3e0_fastphi.LpF P) - 6 * Z.of_nat P + 2 - 3 * Z.of_N (kapF P))%Z.
Lemma KUf_eq P : (1 <= P)%nat -> KUf P = KR P.
Proof. intro HP. unfold KUf. rewrite lin3e0_fastphi.LpF_eq, kapF_eq. exact (proj2 (KUc_ok P HP)). Qed.
Definition hasMarker (R : list run) : bool :=
  match R with (S1, m) :: (S0, G2) :: _ => (m =? 6) && (4096 <=? G2) | _ => false end.
End lin3s17_fast.
