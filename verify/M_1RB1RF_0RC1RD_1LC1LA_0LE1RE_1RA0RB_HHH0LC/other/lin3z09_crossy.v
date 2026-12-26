From Coq Require Import Lia. Unset Lia Cache. Unset Nia Cache.
(* lin3z09: CROSS (index 1000000 + k) with the one-pass landing test lin3z09_land.landY and all constants of a move computed once, for
   L3 = 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC.   crossMoveY_sound : crossMoveY x = Some (y, k) -> sdenL x -[tm]->* sdenL y. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_rules lin3t_round lin3k_phi lin3b1_jump.
From L3 Require Import lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim lin3e0_sim7 lin3s4_sim lin3r2_halt lin3r6_sym.
From L3 Require Import lin3r8_sym lin3r8_abs lin3r8_cont lin3r8_tab lin3s3_ret lin3s3_fdesc.
From L3 Require Import lin3r15_cont lin3r16_win lin3r19_jump lin3r20_round lin3r20_jumpc lin3r20_mtab lin3s7_blk lin3s7_cells lin3r13_psi lin3e8_arith lin3e9_unit lin3e9_inv lin3e15_psi lin3e15_ucls lin3e15_cross lin3e15_inst.
From L3 Require Import lin3s10_lm lin3s11_tape lin3s11_frame lin3s14_ltape lin3e11_left lin3s17_cross lin3s17_fast lin3c7_cross.
From L3 Require lin3e1b_fastphi2 lin3e0_fastphi lin3s10_core lin3c1_cfdesc lin3s11_train.
From L3 Require Import lin3z09_blk.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require lin3s5_vdesc lin3s4_traing lin3s10_core lin3c1_cfdesc lin3e1b_fastphi2 lin3e0_fastphi.
From L3 Require Import lin3z09_blk.
From L3 Require Import lin3z09_cross lin3z09_land lin3z09_h2 lin3z09_kern.
Set Warnings "-abstract-large-number".
Local Open Scope N_scope.
Record cK := mkCK { kA : Z; kK : Z; kW : Z; kL1 : Z; kL0 : Z; kS1t : N; kS1f : N; kS0t : N; kS0f : N; kSc : N }.
Definition mkK (P : nat) (A K : Z) : cK :=
  mkCK A K (4 ^ Z.of_nat (S P))%Z (2 * Z.of_nat (S P))%Z (2 * Z.of_nat P)%Z
    (offR (FO (S P) t1) (regN true)) (offR (FO (S P) t1) (regN false)) (offR (FO P t1) (regN true)) (offR (FO P t1) (regN false)) (scN P).
Definition idY (E : Z) (c L : _) : N := Z.to_N (E + Z.of_N c + L) / 3.
Definition s1Y (k : cK) (c : ucl) (Yh : Z) (cu : N) (hb : bool) : N :=
  idY (4 * Yh + uAl c) (cu + cellsW (uvo c)) (kL1 k) + (if hb then kS1t k else kS1f k).
Definition n1Y (k : cK) (c : ucl) (Yh : Z) (cu : N) (hb : bool) : N :=
  3 * (kSc k - (idY Yh (cu + cellsW (uvi c)) (kL0 k) + (if hb then kS0t k else kS0f k))) + 2 + udc c.
Definition YhY (k : cK) (Y0 : Z) (hb : bool) : Z := if hb then (Y0 - kW k)%Z else Y0.
Lemma YhY_ok P A K r hb : YhY (mkK P A K) (A - 4 * Z.of_N (r / 4))%Z hb = YhOf A P r hb.
Proof. unfold YhY, YhOf, mkK. cbn [kW]. destruct hb; [reflexivity|]. rewrite Z.sub_0_r. reflexivity. Qed.
Lemma K_s1 P r c cu hb A K : s1Y (mkK P A K) c (YhY (mkK P A K) (A - 4 * Z.of_N (r / 4))%Z hb) cu hb = exSf c P (YhOf A P r hb) cu hb.
Proof. rewrite YhY_ok. unfold s1Y, exSf, stOf, idY, idxF, mkK. cbn [kL1 kS1t kS1f]. destruct hb; reflexivity. Qed.
Lemma K_n1 P r c cu hb A K : n1Y (mkK P A K) c (YhY (mkK P A K) (A - 4 * Z.of_N (r / 4))%Z hb) cu hb = exNf c P (YhOf A P r hb) cu hb.
Proof. rewrite YhY_ok. unfold n1Y, exNf, stOf, idY, idxF, mkK. cbn [kL0 kS0t kS0f kSc]. destruct hb; reflexivity. Qed.

Fixpoint firstLandY (M : N) (ys : list cY) (Y0 : Z) (rm r : N) : option (ucl * N * bool) :=
  match ys with
  | [] => None
  | y :: ys' => match landY M y Y0 rm r with Some (cu, hb) => Some (cC y, cu, hb) | None => firstLandY M ys' Y0 rm r end
  end.
Lemma land34 r : N.land r 3 = r mod 4.
Proof. change 3 with (N.ones 2). rewrite N.land_ones. reflexivity. Qed.
Lemma shr4 r : N.shiftr r 2 = r / 4.
Proof. rewrite N.shiftr_div_pow2. reflexivity. Qed.
Lemma firstLandY_ok P r : forall cs, forallb (fun c => Nat.leb (length (uvi c)) P && Nat.eqb (length (uvo c)) (S (length (uvi c)))) cs = true ->
  forall c cu hb, firstLandY (N.of_nat P + 8) (map (mkY (N.of_nat P + 8) P) cs) (AP P - 4 * Z.of_N (N.shiftr r 2))%Z (N.land r 3) r = Some (c, cu, hb) ->
  In c cs /\ exists u, LandW c P r u hb /\ cu = cellsW u.
Proof.
  rewrite land34, shr4. induction cs as [|c0 cs IH]; intros Hl c cu hb H; cbn [map firstLandY] in H; [discriminate|].
  cbn [forallb] in Hl. apply andb_prop in Hl as [H0 Hl]. apply andb_prop in H0 as [H1 H2]. apply Nat.leb_le in H1. apply Nat.eqb_eq in H2.
  destruct (landY _ (mkY _ P c0) _ _ r) as [[cu0 hb0]|] eqn:E.
  - injection H as <- <- <-. destruct (landY_ok (N.of_nat P + 8) P c0 _ r _ _ H1 H2 ltac:(lia) E) as (u & E1 & E2).
    split; [left; reflexivity|]. exists u. split; [exact (landW_ok _ _ _ _ _ (landZ_imp _ _ _ _ _ E1))|exact E2].
  - destruct (IH Hl _ _ _ H) as [I1 I2]. split; [right; exact I1|exact I2].
Qed.

Fixpoint crossRY (M : N) (ys : list cY) (k : cK) (R L : list run) (s n G r : N) {struct R} : crossRes :=
  match R with
  | (S1, m) :: (S0, G2) :: R' =>
    if (m =? 6) && (4096 <=? G2) then
      let Y0 := (kA k - 4 * Z.of_N (N.shiftr r 2))%Z in
      match firstLandY M ys Y0 (N.land r 3) r with
      | Some (c, cu, hb) =>
        let Yh := YhY k Y0 hb in
        let s1 := s1Y k c Yh cu hb in let n1 := n1Y k c Yh cu hb in
        let L1 := stackN [2; 6 + 3 * s + n] ++ L in
        let rn := (Z.of_N G2 - 4 + 4 * Z.of_N r - kK k)%Z in
        if (0 <=? rn)%Z then
          let '(k0, L', s', n', G', R'') := crossRY M ys k R' L1 s1 n1 (G2 - ue c) (Z.to_N rn) in
          (S k0, L', s', n', G', R'')
        else (1%nat, L1, s1, n1, G2 - ue c, R')
      | None => (O, L, s, n, G, R)
      end
    else (O, L, s, n, G, R)
  | _ => (O, L, s, n, G, R)
  end.

Theorem crossRY_sound cs P : clsOK cs -> forallb (fun c => Nat.leb (length (uvi c)) P && Nat.eqb (length (uvo c)) (S (length (uvi c)))) cs = true -> (1 <= P)%nat -> forall R L s n G r k L' s' n' G' R'',
  s <= 2 * LpN (S P) -> (Z.of_N G - Z.of_N (bOf (S P) s) = Z.of_N r)%Z ->
  crossRY (N.of_nat P + 8) (map (mkY (N.of_nat P + 8) P) cs) (mkK P (AP P) (KR P)) R L s n G r = (k, L', s', n', G', R'') ->
  s' <= 2 * LpN (S P) /\
  forall zl zr,
    cfgR (den L zl) (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> den R zr) -[tm]->*
    cfgR (den L' zl) (N.to_nat n') (enc (phiO (S P) (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat G') *> den R'' zr).
Proof.
  intros Hcs Hlen HP.
  assert (Stop : forall R L s n G k L' s' n' G' R'', s <= 2 * LpN (S P) ->
            (O, L, s, n, G, R) = (k, L', s', n', G', R'') ->
            s' <= 2 * LpN (S P) /\ forall zl zr,
              cfgR (den L zl) (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> den R zr) -[tm]->*
              cfgR (den L' zl) (N.to_nat n') (enc (phiO (S P) (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat G') *> den R'' zr)).
  { intros R L s n G k L' s' n' G' R'' Hs E. injection E as <- <- <- <- <- <-. split; [exact Hs|].
    intros zl zr. apply evstep_refl. }
  fix IH 1. intros R L s n G r k L' s' n' G' R'' Hs Hr.
  destruct R as [|[b1 m] R1]; [apply Stop; exact Hs|].
  destruct b1; [apply Stop; exact Hs|].
  destruct R1 as [|[b2 G2] R']; [apply Stop; exact Hs|].
  destruct b2; [|apply Stop; exact Hs].
  cbn [crossRY kA kK].
  destruct ((m =? 6) && (4096 <=? G2)) eqn:Eb; [|apply Stop; exact Hs].
  apply andb_prop in Eb as [Em HG2]. apply N.eqb_eq in Em. subst m. apply N.leb_le in HG2.
  cbv zeta.
  destruct (firstLandY _ (map (mkY (N.of_nat P + 8) P) cs) _ (N.land r 3) r) as [[[c cu] hb]|] eqn:EL; [|apply Stop; exact Hs].
  destruct (firstLandY_ok P r cs Hlen _ _ _ EL) as (Hin & u & HL & Ecu).
  destruct (Hcs c Hin) as (Hok & Hue & Hrun).
  assert (Hb : bOf (S P) s <= G) by lia.
  assert (Er : G - bOf (S P) s = r) by lia.
  rewrite <- Er in HL.
  assert (U := fun l0 rr => eG_unit_w c Hok Hrun P HP s n G G2 l0 rr u hb Hs Hb HL HG2).
  cbv zeta in U. rewrite Er in U, HL.
  destruct (exit_fast c P r u hb Hok HL) as [ES EN]. rewrite ES, EN in U.
  change (kA (mkK P (AP P) (KR P))) with (AP P). change (kK (mkK P (AP P) (KR P))) with (KR P). rewrite shr4.
  rewrite (K_s1 P r c cu hb), (K_n1 P r c cu hb), Ecu by reflexivity.
  set (s1 := exSf c P (YhOf (AP P) P r hb) (cellsW u) hb) in *.
  set (n1 := exNf c P (YhOf (AP P) P r hb) (cellsW u) hb) in *.
  destruct (U 0inf 0inf) as (Hs1 & _ & _ & HR & _).
  assert (Run1 : forall zl zr,
    cfgR (den L zl) (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> den ((S1, 6) :: (S0, G2) :: R') zr) -[tm]->*
    cfgR (den (stackN [2; 6 + 3 * s + n] ++ L) zl) (N.to_nat n1) (enc (phiO (S P) (N.to_nat s1)))
         (tc t1 *> [S0]^^(N.to_nat (G2 - ue c)) *> den R' zr)).
  { intros zl zr. destruct (U (den L zl) (den R' zr)) as (_ & _ & _ & _ & Run1).
    rewrite stackN_den. cbn [map den].
    replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n)%nat by lia.
    exact Run1. }
  destruct (Z.leb_spec 0 (Z.of_N G2 - 4 + 4 * Z.of_N r - KR P)) as [Hrn|Hrn].
  - destruct (crossRY (N.of_nat P + 8) (map (mkY (N.of_nat P + 8) P) cs) (mkK P (AP P) (KR P)) R' (stackN [2; 6 + 3 * s + n] ++ L) s1 n1 (G2 - ue c)
               (Z.to_N (Z.of_N G2 - 4 + 4 * Z.of_N r - KR P))) as [[[[[k1 L1] s2] n2] G1] R1] eqn:ER.
    intro E. injection E as <- <- <- <- <- <-.
    assert (Hinv : (Z.of_N (G2 - ue c) - Z.of_N (bOf (S P) s1) = Z.of_N (Z.to_N (Z.of_N G2 - 4 + 4 * Z.of_N r - KR P)))%Z) by lia.
    destruct (IH R' _ _ _ _ _ _ _ _ _ _ _ Hs1 Hinv ER) as (Hs' & Run2).
    split; [exact Hs'|]. intros zl zr. eapply evstep_trans; [apply Run1|apply Run2].
  - intro E. injection E as <- <- <- <- <- <-. split; [exact Hs1|]. exact Run1.
Qed.


(* ---------- the arrival register and the first budget ---------- *)
Definition canonArrY (x : lscfg) : option (nat * N * N * N * list run * list run * list titem) :=
  match x with
  | ((c, Z), []) =>
    match mklmvSW2 c with
    | Some v =>
      match vdec v, vR v with
      | Some (FO q t1, s), (S0, G) :: Rt =>
        if tail_eqb (vT v) t1 then if list_nat_eqb (vDg v) (fst (phiFNH2 (FO q t1) s))
        then Some (q, s, vn v, G, vL0 v, Rt, Z) else None else None
      | _, _ => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma canonArrY_eq x : canonArrY x = canonArrS x.
Proof.
  unfold canonArrY, canonArrS. destruct x as [[c Z] [|z ZL]]; [|reflexivity]. rewrite mklmvSW2_eq. destruct (mklmvS c) as [v|]; [|reflexivity].
  destruct (vdec v) as [[[q T|q T|q|q] s]|]; try reflexivity. destruct T; try reflexivity. destruct (vR v) as [|[[] G] Rt]; try reflexivity.
  rewrite phiFNH2_eq. destruct (tail_eqb (vT v) t1); reflexivity.
Qed.
Definition endY (q : nat) (T : tailT) : nat :=
  cdiff (enc (phiONH2 q 0)) T (enc (1 :: 0 :: dg (blkY q (lin3e0_fastphi.LpF q - 1)) ++ [0])%nat) T.
Definition cQY (q : nat) : nat :=
  match roundT (enc (phiONH2 (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 1))) t1 with Some (_, _, c) => c | None => 0%nat end.
Definition bOfY (q : nat) (s : N) : N := usedWQY (FO q t1) s s + N.of_nat (endY q t1) + N.of_nat (cQY q).
Lemma phiOF_Y q s : phiONH2 q s = lin3e1b_fastphi2.phiONW2 q s.
Proof. exact (lin3z09_kern.phiOY_eq q s). Qed.
Lemma bOfY_eq q s : bOfY q s = bOf q s.
Proof.
  rewrite <- bOfF_eq. unfold bOfY, bOfF, cQY, cQ, endY, lin3c1_cfdesc.usedEndF4, phiOF.
  rewrite usedWQY_eq, lin3s5_vdesc.usedWQ_eq, lin3s4_traing.usedW_eq, lin3s10_core.usedFNC_eq, !phiOF_Y, blkY_W2. reflexivity.
Qed.
Definition lenOK (P : nat) : bool := forallb (fun c => Nat.leb (length (uvi c)) P && Nat.eqb (length (uvo c)) (S (length (uvi c)))) allcls.
Definition crossMoveY (x : lscfg) : option (lscfg * nat) :=
  match canonArrY x with
  | Some (S P, s, n, G, L0, Rt, Z) =>
    if ((1 <=? P)%nat && hasMarker Rt && lenOK P && (s <=? 2 * LpN (S P)))%bool then
      let b := bOfY (S P) s in
      if b <=? G then
        let '(k, L', s', n', G', R'') := crossRY (N.of_nat P + 8) (map (mkY (N.of_nat P + 8) P) allcls) (mkK P (APz P) (KUz P)) Rt L0 s n G (G - b) in
        match k with O => None | S _ => Some (outCfg P L' s' n' G' R'' Z, k) end
      else None
    else None
  | _ => None
  end.

Theorem crossMoveY_sound x y k : crossMoveY x = Some (y, k) -> sdenL x -[tm]->* sdenL y.
Proof.
  unfold crossMoveY. rewrite canonArrY_eq. destruct (canonArrS x) as [[[[[[[q s] n] G] L0] Rt] Z]|] eqn:EA; [|discriminate].
  destruct q as [|P]; [discriminate|].
  destruct ((1 <=? P)%nat && hasMarker Rt && lenOK P && (s <=? 2 * LpN (S P)))%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Eb Hs]. apply andb_prop in Eb as [Eb Hlen]. apply andb_prop in Eb as [HP _].
  apply Nat.leb_le in HP. apply N.leb_le in Hs. cbv zeta.
  rewrite bOfY_eq, (APz_eq P HP), (KUz_eq P HP).
  destruct (N.leb_spec (bOf (S P) s) G) as [Hb|]; [|discriminate].
  destruct (crossRY (N.of_nat P + 8) (map (mkY (N.of_nat P + 8) P) allcls) (mkK P (AP P) (KR P)) Rt L0 s n G (G - bOf (S P) s)) as [[[[[k1 L1] s1] n1] G1] R1] eqn:ER.
  destruct k1 as [|k1]; [discriminate|]. intro H. injection H as <- <-.
  assert (Hinv : (Z.of_N G - Z.of_N (bOf (S P) s) = Z.of_N (G - bOf (S P) s))%Z) by lia.
  destruct (crossRY_sound allcls P allcls_ok Hlen HP _ _ _ _ _ _ _ _ _ _ _ _ Hs Hinv ER) as (_ & Run).
  rewrite (canonArrS_den _ _ _ _ _ _ _ _ EA), outCfg_den. apply Run.
Qed.
