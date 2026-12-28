(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c1_to_s8_bor c4_to_e30_gen c4_to_r14_win c6_to_z09_h2 c7_to_e531_head c7_to_z04_vdsum d0_to_e18_cycle
 d18_to_d26_hand d25_to_s5_absorb d27_to_s14_ffast e0_to_e0_fastphi e12_to_e12_place e15_to_e17_bval e1b_to_e1b_sim8 e47_to_s17_sim e4_to_s17_fast
 e9_to_e16_pi m3_to_s6_dd r2_to_r6_sym r_to_t_count s14_to_zh_engine z09_to_zh_pack.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3c4_cchild.
Import lin3k_phi lin3s7_child lin3s8_bor.
Definition fastOf8D (P : nat) (f : option fstate) (G : N) : option (N * fstate) :=
  match f with
  | Some (LP, xm, rho, Dv, b) =>
    match lin3c4_cdiv.fastStep8D P rho Dv b G with
    | Some (k1, rho2, D2) => Some (k1, ((4 * LP + 1)%N, xm, rho2, D2, pDp))
    | None => None
    end
  | None => None
  end.
Lemma fastOf8D_eq P f G : fastOf8D P f G = fastOf8 P f G.
Proof.
  unfold fastOf8D, fastOf8. destruct f as [[[[[LP xm] rho] Dv] b]|]; [|reflexivity].
  rewrite lin3c4_cdiv.fastStep8D_eq. reflexivity.
Qed.
End lin3c4_cchild.

Module lin3z09_crossy.
(* Cross uses the general landing law. Twelve low digits suffice in both opening scripts. *)
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_fast lin3r8_sym lin3r8_tab lin3s3_ret lin3s3_fdesc lin3r15_cont lin3r20_jumpc
 lin3s7_blk lin3e9_unit lin3e9_inv lin3e15_ucls lin3e15_cross lin3e15_inst lin3s10_lm lin3s11_tape lin3s11_frame lin3s14_ltape lin3s17_cross lin3s17_fast
 lin3c7_cross lin3z09_blkw lin3z09_reg lin3z09_h2 lin3z09_kern.
Set Warnings "-abstract-large-number".
Local Open Scope N_scope.
Record cK := mkCK { kA : Z; kK : Z; kW : Z; kL1 : Z; kL0 : Z; kS1t : N; kS1f : N; kS0t : N; kS0f : N; kSc : N }.
Definition mkK (P : nat) (A K : Z) : cK :=
  mkCK A K (4 ^ Z.of_nat (S P))%Z (2 * Z.of_nat (S P))%Z (2 * Z.of_nat P)%Z
    (offR (FO (S P) t1) (regN true)) (offR (FO (S P) t1) (regN false)) (offR (FO P t1) (regN true)) (offR (FO P t1) (regN false)) (scN P).
Definition idY (E : Z) (c L : _) : N := dv3 (Z.to_N (E + Z.of_N c + L)).
Lemma idY_eq E c L : idY E c L = Z.to_N (E + Z.of_N c + L) / 3.
Proof. apply dv3_eq. Qed.
Definition s1Y (k : cK) (c : ucl) (Yh : Z) (cu : N) (hb : bool) : N :=
  idY (4 * Yh + uAl c) (cu + cellsW (uvo c)) (kL1 k) + (if hb then kS1t k else kS1f k).
Definition n1Y (k : cK) (c : ucl) (Yh : Z) (cu : N) (hb : bool) : N :=
  3 * (kSc k - (idY Yh (cu + cellsW (uvi c)) (kL0 k) + (if hb then kS0t k else kS0f k))) + 2 + udc c.
Definition YhY (k : cK) (Y0 : Z) (hb : bool) : Z := if hb then (Y0 - kW k)%Z else Y0.
Lemma YhY_ok P A K r hb : YhY (mkK P A K) (A - 4 * Z.of_N (r / 4))%Z hb = YhOf A P r hb.
Proof. unfold YhY, YhOf, mkK. cbn [kW]. destruct hb; [reflexivity|]. rewrite Z.sub_0_r. reflexivity. Qed.
Lemma K_s1 P r c cu hb A K : s1Y (mkK P A K) c (YhY (mkK P A K) (A - 4 * Z.of_N (r / 4))%Z hb) cu hb = exSf c P (YhOf A P r hb) cu hb.
Proof. rewrite YhY_ok. unfold s1Y, exSf, stOf. rewrite idY_eq. unfold idxF, mkK. cbn [kL1 kS1t kS1f]. destruct hb; reflexivity. Qed.
Lemma K_n1 P r c cu hb A K : n1Y (mkK P A K) c (YhY (mkK P A K) (A - 4 * Z.of_N (r / 4))%Z hb) cu hb = exNf c P (YhOf A P r hb) cu hb.
Proof. rewrite YhY_ok. unfold n1Y, exNf, stOf. rewrite idY_eq. unfold idxF, mkK. cbn [kL0 kS0t kS0f kSc]. destruct hb; reflexivity. Qed.

Definition low12 (a : Z) := Z.land a (Z.ones 26).
Lemma low12_eq a : low12 a = (a mod mZ 12)%Z.
Proof. unfold low12. rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma short12 a c P r : WokG (low12 a) c P 12 r = WokG a c P 12 r.
Proof.
  rewrite low12_eq. unfold WokG.
  replace ((a mod mZ 12 + uD c - (r - r mod 4)) mod mZ 12)%Z
     with ((a + uD c - (r - r mod 4)) mod mZ 12)%Z; [reflexivity|].
  rewrite (Zminus_mod (a + uD c)), (Zminus_mod (a mod mZ 12 + uD c)), Z.add_mod_idemp_l by (pose proof (mZ_pos 12); lia). reflexivity.
Qed.
Fixpoint firstLandY P (cs:list ucl) (k:cK) (r:N) : option (ucl * N * bool) :=
  match cs with
  | [] => None
  | c :: cs' =>
    let Y := (kA k - (Z.of_N r - Z.of_N (ub c)) + uD c)%Z in
    if WokG (low12 (kA k)) c P 12 (low12 (Z.of_N r)) && (RloG c P <=? r) && (0 <=? Y)%Z && (Y <? 2 * kW k)%Z then
      let Yn := Z.to_N (kA k - 4 * Z.of_N (N.shiftr r 2) + uD c) in
      Some (c, cellsW (firstn (P - length (uvi c)) (lowWL Yn P)), (kW k <=? Z.of_N Yn)%Z)
    else firstLandY P cs' k r
  end.
Lemma shr4 r : N.shiftr r 2 = r / 4.
Proof. rewrite N.shiftr_div_pow2. reflexivity. Qed.
Lemma firstLandY_ok P r : forall cs c cu hb,
  firstLandY P cs (mkK P (AP P) (KR P)) r = Some (c, cu, hb) ->
  In c cs /\ exists u, LandW c P r u hb /\ cu = cellsW u.
Proof.
  induction cs as [|a cs IH]; intros c cu hb H; cbn [firstLandY kA kW] in H; [discriminate|].
  match type of H with context [if ?b then _ else _] => destruct b eqn:E end.
  - injection H as <- <- <-. split; [left; reflexivity|].
    apply andb_prop in E as [E H2]. apply andb_prop in E as [E H1]. apply andb_prop in E as [E H0].
    apply Z.ltb_lt in H2. apply Z.leb_le in H1. apply N.leb_le in H0.
    rewrite short12, low12_eq in E.
    pose proof (WokG_word _ _ _ _ r E eq_refl ltac:(split; [lia|split; [exact H1|exact H2]])) as W.
    cbv zeta in W. rewrite lowWL_eq. unfold Y1 in W. rewrite <- shr4 in W.
    assert (Eq : forall x y, (Z.of_N x <=? Z.of_N y)%Z = (x <=? y)).
    { clear. intros x y. destruct (Z.leb_spec (Z.of_N x) (Z.of_N y)), (N.leb_spec x y); [reflexivity|lia|lia|reflexivity]. }
    rewrite <- Eq, N2Z.inj_pow, nat_N_Z in W.
    eexists. split; [exact W|reflexivity].
  - destruct (IH c cu hb H) as [I W]. split; [right; exact I|exact W].
Qed.

Fixpoint crossRY (P : nat) (cs : list ucl) (k : cK) (R L : list run) (s n G r : N) {struct R} : crossRes :=
  match R with
  | (S1, m) :: (S0, G2) :: R' =>
    if (m =? 6) && (4096 <=? G2) then
      let Y0 := (kA k - 4 * Z.of_N (N.shiftr r 2))%Z in
      match firstLandY P cs k r with
      | Some (c, cu, hb) =>
        let Yh := YhY k Y0 hb in
        let s1 := s1Y k c Yh cu hb in let n1 := n1Y k c Yh cu hb in
        let L1 := stackN [2; 6 + 3 * s + n] ++ L in
        let rn := (Z.of_N G2 - 4 + 4 * Z.of_N r - kK k)%Z in
        if (0 <=? rn)%Z then
          let '(k0, L', s', n', G', R'') := crossRY P cs k R' L1 s1 n1 (G2 - ue c) (Z.to_N rn) in
          (S k0, L', s', n', G', R'')
        else (1%nat, L1, s1, n1, G2 - ue c, R')
      | None => (O, L, s, n, G, R)
      end
    else (O, L, s, n, G, R)
  | _ => (O, L, s, n, G, R)
  end.

Theorem crossRY_sound cs P : clsOK cs -> (1 <= P)%nat -> forall R L s n G r k L' s' n' G' R'',
  s <= 2 * LpN (S P) -> (Z.of_N G - Z.of_N (bOf (S P) s) = Z.of_N r)%Z ->
  crossRY P cs (mkK P (AP P) (KR P)) R L s n G r = (k, L', s', n', G', R'') ->
  s' <= 2 * LpN (S P) /\
  forall zl zr,
    cfgR (den L zl) (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> den R zr) -[tm]->*
    cfgR (den L' zl) (N.to_nat n') (enc (phiO (S P) (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat G') *> den R'' zr).
Proof.
  intros Hcs HP.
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
  destruct (firstLandY P cs (mkK P (AP P) (KR P)) r) as [[[c cu] hb]|] eqn:EL; [|apply Stop; exact Hs].
  destruct (firstLandY_ok P r cs _ _ _ EL) as (Hin & u & HL & Ecu).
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
  - destruct (crossRY P cs (mkK P (AP P) (KR P)) R' (stackN [2; 6 + 3 * s + n] ++ L) s1 n1 (G2 - ue c)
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
  cdiff (enc (phiOY q 0)) T (enc (1 :: 0 :: dg (blkY q (lin3e0_fastphi.LpF q - 1)) ++ [0])%nat) T.
Definition cQY (q : nat) : nat :=
  match roundT (enc (phiOY (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 1))) t1 with Some (_, _, c) => c | None => 0%nat end.
Definition bOfY (q : nat) (s : N) : N := usedWQY (FO q t1) s s + N.of_nat (endY q t1) + N.of_nat (cQY q).
Lemma bOfY_eq q s : bOfY q s = bOf q s.
Proof.
  rewrite <- bOfF_eq. unfold bOfY, bOfF, cQY, cQ, endY, lin3s6_fdesc.usedEndF6, phiOF.
  rewrite usedWQY_eq, lin3s5_vdesc.usedWQ_eq, lin3s4_traing.usedW_eq, lin3s10_core.usedFNC_eq, !phiOY_eq, blkY_W2. reflexivity.
Qed.
Definition outCfgY (P : nat) (L : list run) (s n G : N) (R : list run) (Z : list titem) : lscfg :=
  ((outY L n (phiOY (S P) s) t1 ((S0, G) :: R), Z), []).
Lemma outCfgY_eq P L s n G R Z : outCfgY P L s n G R Z = outCfg P L s n G R Z.
Proof. unfold outCfgY, outCfg. rewrite outY_eq, phiOY_eq. reflexivity. Qed.
Definition crossMoveY (x : lscfg) : option (lscfg * nat) :=
  match canonArrY x with
  | Some (S P, s, n, G, L0, Rt, Z) =>
    if ((1 <=? P)%nat && hasMarker Rt && (s <=? 2 * LpN (S P)))%bool then
      let b := bOfY (S P) s in
      if b <=? G then
        let '(k, L', s', n', G', R'') := crossRY P allcls (mkK P (APf P) (KUf P)) Rt L0 s n G (G - b) in
        match k with O => None | S _ => Some (outCfgY P L' s' n' G' R'' Z, k) end
      else None
    else None
  | _ => None
  end.

Theorem crossMoveY_sound x y k : crossMoveY x = Some (y, k) -> sdenL x -[tm]->* sdenL y.
Proof.
  unfold crossMoveY. rewrite canonArrY_eq. destruct (canonArrS x) as [[[[[[[q s] n] G] L0] Rt] Z]|] eqn:EA; [|discriminate].
  destruct q as [|P]; [discriminate|].
  destruct ((1 <=? P)%nat && hasMarker Rt && (s <=? 2 * LpN (S P)))%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Eb Hs]. apply andb_prop in Eb as [HP _].
  apply Nat.leb_le in HP. apply N.leb_le in Hs. cbv zeta.
  rewrite bOfY_eq, (APf_eq P HP), (KUf_eq P HP).
  destruct (N.leb_spec (bOf (S P) s) G) as [Hb|]; [|discriminate].
  destruct (crossRY P allcls (mkK P (AP P) (KR P)) Rt L0 s n G (G - bOf (S P) s)) as [[[[[k1 L1] s1] n1] G1] R1] eqn:ER.
  destruct k1 as [|k1]; [discriminate|]. intro H. injection H as <- <-.
  assert (Hinv : (Z.of_N G - Z.of_N (bOf (S P) s) = Z.of_N (G - bOf (S P) s))%Z) by lia.
  destruct (crossRY_sound allcls P allcls_ok HP _ _ _ _ _ _ _ _ _ _ _ _ Hs Hinv ER) as (_ & Run).
  rewrite (canonArrS_den _ _ _ _ _ _ _ _ EA), outCfgY_eq, outCfg_den. apply Run.
Qed.
End lin3z09_crossy.

Module lin3z09_child.
(* Over the word map lin3z09_blkw.blkY (constant work per letter). *)
Import lin3s5_child lin3d31_child lin3s7_blk lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s10_core lin3s10_lm
 lin3s7_cells lin3s7_child lin3s8_bor lin3m3_child lin3s11_tape lin3r13_tlaw lin3r14_win lin3r14_train lin3s11_train lin3s15_child lin3s14_ltape lin3s14_rmac2
 lin3z09_blkw lin3z09_kern lin3z09_win lin3z09_reg.
Local Open Scope N_scope.
Lemma gC_LpN j : gC j = 6 * LpN j.
Proof.
  unfold gC. rewrite N.shiftl_1_l. pose proof (gap_pow j) as H. lia.
Qed.
Local Lemma regGaps_head p m : regGaps (S p) (S m) = 6*LpN (S p) :: regGaps p m. Proof. reflexivity. Qed.
(* The train includes the final gap gC 1, leaving only the closing marker. *)
Lemma chain_train fu fc m : forall P s xm rho Dv b acc kk rho' D',
  fsRun P rho Dv b (regGaps (S m) (S m)) = Some (kk,rho',D') ->
  lin3s8_bor.chainF8 fu fc P s (gC (S m)) (Some (LpN P,xm,rho,Dv,b))
    (lin3s8_bor.gapsC m ++ [6]) acc =
  lin3s8_bor.chainF8 fu fc (P+S m) (sOf xm (LpN (P+S m)) rho') 6
    (Some (LpN (P+S m),xm,rho',D',pDp)) [] (acc+3*kk).
Proof.
  induction m as [|m IH]; intros P s xm rho Dv b acc kk rho' D' Hr;
    rewrite regGaps_head in Hr; cbn [fsRun] in Hr; rewrite <- gC_LpN in Hr;
    destruct (fastStep8 P rho Dv b _) as [[[k1 rho2] D2]|] eqn:Ef;try discriminate.
  - cbn [regGaps fsRun] in Hr. injection Hr as <- <- <-.
    rewrite Nat.add_1_r, N.add_0_r. change (lin3s8_bor.gapsC 0) with (@nil N).
    cbn [app lin3s8_bor.chainF8]. unfold fastOf8 at 1. rewrite Ef. reflexivity.
  - rewrite gapsC_S. cbn [app lin3s8_bor.chainF8]. unfold fastOf8 at 1. rewrite Ef.
    destruct (fsRun (S P) rho2 D2 pDp (regGaps (S m) (S m))) as [[[k2 rho3] D3]|] eqn:Er; [|discriminate].
    injection Hr as <- <- <-.
    change (4*LpN P+1) with (LpN (S P)).
    rewrite (IH (S P) _ xm rho2 D2 pDp _ k2 rho3 D3 Er).
    replace (S P + S m)%nat with (P + S (S m))%nat by lia. replace (acc+3*k1+3*k2) with (acc+3*(k1+k2)) by lia. reflexivity.
Qed.
Definition trainJY (j P : nat) (G : N) (f : option fstate) : option (nat * N * N * fstate * N) :=
  match f with
  | Some (LP, xm, rho, Dv, b) =>
    if G =? gC (S j) then if LP =? lin3e0_fastphi.LpF P then if trainChkY P (3 * rho - Dv) Dv b (S j) (S j) then
      let '(rho', Dv') := regStateF P rho Dv b (S j) (S j) in
      let LP' := lin3e0_fastphi.LpF (P + S j) in
      Some ((P + S j)%nat, sOf xm LP' rho', 6, (LP', xm, rho', Dv', pDp), gS2C (S j) (S j) + Dv - Dv' - bD b)
    else None else None else None
  | None => None
  end.
Definition sizeOK (j : nat) (f : option fstate) : bool :=
  match f with Some (_, _, rho, Dv, _) => (2 * 4 ^ N.of_nat (S (S j)) <=? 3 * rho - Dv) | None => false end.
Lemma trainJY_sound fu fc j P s G f acc r : FInv P s f -> trainJY j P G f = Some r ->
  let '(P',s',G',f',inc) := r in
  lin3s8_bor.chainF8 fu fc P' s' G' (Some f') [] (acc+inc) =
  lin3s8_bor.chainF8 fu fc P s G f (lin3s8_bor.gapsC j ++ [6]) acc.
Proof.
  destruct f as [[[[[LP xm] rho] Dv] b]|];[|discriminate]. intros (HLP & _ & HI). unfold trainJY.
  destruct (G =? gC (S j)) eqn:HG;[|discriminate].
  destruct (LP =? _);[|discriminate]. apply N.eqb_eq in HG. subst G LP.
  destruct (trainChkY _ _ _ _ _ _) eqn:E;[|discriminate].
  destruct (trainChkY_sound _ _ _ _ _ _ HI E) as (H & k & rho' & D' & T & E1 & E2).
  rewrite E1. intro Hs. injection Hs as <-. cbv beta iota.
  etransitivity;[|symmetry;exact (chain_train fu fc j P s xm rho Dv b acc k rho' D' T)]. rewrite lin3e0_fastphi.LpF_eq,E2.
  reflexivity.
Qed.
Fixpoint chainGY (fu fc tries j : nat) (P : nat) (s G : N) (f : option fstate) (acc : N) {struct j} : option ((nat * N * nat) * N) :=
  match j with
  | O => lin3s8_bor.chainF8 fu fc P s G f [6] acc
  | S j' =>
    let try := (Nat.ltb 0 tries && sizeOK j f)%bool in
    match (if try then trainJY j P G f else None) with
    | Some (P', s', G', f', inc) => lin3s8_bor.chainF8 fu fc P' s' G' (Some f') [] (acc + inc)
    | None =>
      let t' := if try then Nat.pred tries else tries in
      let H := gC (S j') in
      match lin3c4_cchild.fastOf8D P f G with
      | Some (k1, (LP2, xm, rho2, D2, b2)) => chainGY fu fc t' j' (S P) (sOf xm LP2 rho2) H (Some (LP2, xm, rho2, D2, b2)) (acc + 3 * k1)
      | None =>
        match slowStep fu fc P s G H with
        | Some (st, G') => let '(_, _, _, P2, s2) := st in chainGY fu fc t' j' P2 s2 G' (anaS P2 s2) (acc + stepIncN st)
        | None => None
        end
      end
    end
  end.
Theorem chainGY_eq fu fc j : forall tries P s G f acc, FInv P s f ->
  chainGY fu fc tries j P s G f acc = lin3s8_bor.chainF8 fu fc P s G f (lin3s8_bor.gapsC j ++ [6]) acc.
Proof.
  induction j as [|j' IH]; intros tries P s G f acc HF; [reflexivity|]. cbn [chainGY]. cbv zeta.
  destruct (if (Nat.ltb 0 tries && sizeOK (S j') f)%bool then trainJY (S j') P G f else None) as [[[[[P' s'] G'] f'] inc]|] eqn:EJ.
  - destruct (Nat.ltb 0 tries && sizeOK (S j') f)%bool; [|discriminate]. exact (trainJY_sound fu fc (S j') P s G f acc _ HF EJ).
  - rewrite lin3c4_cchild.fastOf8D_eq, gapsC_S. cbn [app lin3s8_bor.chainF8].
    destruct (fastOf8 P f G) as [[k1 [[[[LP2 xm2] rho2] D2] b2]]|] eqn:Ef.
    + apply IH. destruct f as [[[[[LP xm] rho] Dv] b]|]; [|discriminate]. unfold fastOf8 in Ef.
      destruct (fastStep8 P rho Dv b G) as [[[k0 rho0] D0]|] eqn:E8; [|discriminate]. injection Ef as <- <- <- <- <- <-. destruct HF as (-> & _ & HI).
      destruct (fastStep8_ok P xm rho Dv b G 0 k0 rho0 D0 HI E8) as [_ HI2]. split; [reflexivity|]. split; [reflexivity|exact HI2].
    + destruct (slowStep fu fc P s G (gC (S j'))) as [[[[[[a1 a2] a3] P2] s2] G2]|]; [|reflexivity]. apply IH, anaS_ok.
Qed.
Local Close Scope N_scope.
Definition childRunX (tries fs fu fc : nat) (P : nat) (rho gbc : N) : option (nat * N * nat * N * nat) :=
  match genHead fs P rho gbc with
  | Some (k1, gc, kr, P0, s0) =>
    match childChkHead P rho gbc (k1, gc, kr, P0, s0) with
    | Some (G0, c) =>
      match chainGY fu fc tries (P - 1) P0 s0 G0 (anaS P0 s0) 0 with
      | Some ((P', s', uf), i) => Some (P', s', uf, (i + 3 * N.of_nat kr + 3 + 3 * k1)%N, c)
      | None => None
      end
    | None => None
    end
  | None => None
  end.
Lemma childRunX_eq tries fs fu fc P rho gbc : childRunX tries fs fu fc P rho gbc = lin3s8_bor.childRun8 fs fu fc P rho gbc.
Proof.
  unfold childRunX, lin3s8_bor.childRun8. destruct (genHead fs P rho gbc) as [[[[[k1 gc] kr] P0] s0]|]; [|reflexivity].
  destruct (childChkHead P rho gbc _) as [[G0 c]|]; [|reflexivity].
  rewrite chainGY_eq by apply anaS_ok. reflexivity.
Qed.
Local Close Scope N_scope.

Definition WOvR (Pb : nat) : list run :=
  match goD (dg (lin3e1b_fastphi2.blkW2 Pb (lin3e0_fastphi.LpF Pb - 1)) ++ [0%nat]) [] with (S1, k) :: r => (S1, (k + 7)%N) :: r | r => (S1, 7%N) :: r end.
Lemma WOvR_eq Pb : WOvR Pb = rle_cells (WOvC Pb).
Proof.
  unfold WOvR, WOvC. rewrite <- (app_nil_r (flat (enc _))). change (@nil run) with (rle_cells []). rewrite goD_eq.
  change (@nil run) with (rle_cells []).
  cbn [app rle_cells]. destruct (rle_cells _) as [|[[] k] r]; [reflexivity|reflexivity|]. cbn [pushc sym_eqb]. do 2 f_equal; try lia.
Qed.
Definition childGY (v : lmv) : bool :=
  match vR v with
  | [] => false
  | _ :: R1 => match vdec v with
               | Some (FE Pb _, _) => let W := WOvR Pb in if rlen (length W + 2) R1 then true else lin3s14_rmac2.stripMis W R1
               | _ => true
               end
  end.
Lemma childGY_eq v : childGY v = lin3s14_rmac2.childG v.
Proof. unfold childGY, lin3s14_rmac2.childG. destruct (vR v); [reflexivity|]. destruct (vdec v) as [[[]]|]; try reflexivity. cbv zeta. rewrite WOvR_eq. reflexivity. Qed.
Definition try_childX (tries fs fu fc : nat) (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vdec v with
  | Some (FE Pb T', rho) =>
    if (tail_eqb (vT v) tE && tail_eqb T' tE && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FE Pb T') rho)) &&
        (3 <=? Pb)%nat)%bool then
    match vR v with
    | (S0, gbc) :: R1 =>
      match strip (WOvR Pb) R1 with
      | Some ((S0, Gr) :: Rt) =>
        match childRunX tries fs fu fc (Pb - 1) rho gbc with
        | Some (P', s', uf, inc, cE) =>
          let U := (lin3s9_uo.UoQ (Pb - 1) + lin3s6_kd.KdC (Pb - 1) + Z.of_nat uf)%Z in
          if (Z.leb 0 U && Z.leb (Z.of_nat cE + U) (Z.of_N Gr))%bool then
            Some (outY (vL0 v) (inc + vn v) (phiOY P' s') t1
                    (pushn S0 (Z.to_N (Z.of_N Gr - Z.of_nat cE - U)) Rt), 0%N)
          else None
        | None => None
        end
      | _ => None
      end
    | _ => None
    end
    else None
  | _ => None
  end.
Lemma try_childX_eq tries fs fu fc v c : try_childX tries fs fu fc v c = try_child10F_v fs fu fc v c.
Proof.
  unfold try_childX, try_child10F_v.
  destruct (vdec v) as [[[Pb T'|P T'|P|P] rho]|]; try reflexivity.
  destruct (_ && _ && _ && _)%bool; [|reflexivity].
  destruct (vR v) as [|[[] gbc] R1]; try reflexivity.
  rewrite WOvR_eq. destruct (strip (rle_cells (WOvC Pb)) R1) as [[|[[] Gr] Rt]|]; try reflexivity.
  rewrite childRunX_eq. destruct (lin3s8_bor.childRun8 fs fu fc (Pb - 1) rho gbc) as [[[[[P' s'] uf] inc] cE]|]; [|reflexivity].
  rewrite outY_eq, phiOY_eq. reflexivity.
Qed.
End lin3z09_child.

Module lin3z09_eng.
(* the rules of the scripted run; the run itself: lin3zh_small, its scripts: lin3z08_st, lin3z08_l3.
   (a) the word map has constant work per letter (lin3z09_blkw.blkY) and the jump searches count cells without words (lin3z09_kern);
   (b) the fold of regular trains (lin3s21_fold.foldL) is not tried after every move: the script says where;
   (c) walk does not measure the left list (lin3z09_m9.walkY).
   Every rule is sound. *)
Import lin3b1_jump lin3b2_rle lin3s11_tape lin3s11_frame lin3s14_ltape lin3s20_junc lin3s21_fold lin3r_rules lin3t_round lin3s10_lm lin3s14_rmac2
 lin3s15_child lin3s14_lmove lin3e47_frame lin3e47_fast lin3c6_eng lin3z09_h2 lin3z09_crossy lin3z09_child lin3z09_m9 lin3z09_reg lin3z09_fd lin3zh_pack.
Definition juncX (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, Z), ZL) =>
    if smallRuns Z then
      let c2 := appR c (matI Z) in
      let '(_, LL, _, _) := c in
      if len2 LL then
        match mklmvY c2 with
        | Some v => match try_junc_v2 v c2 with Some (c', k) => Some (((c', []), ZL), k) | None => None end
        | None => None
        end
      else None
    else None
  end.
Lemma juncX_eq x : juncX x = juncT x.
Proof. destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR]. unfold juncX, juncT. rewrite mklmvY_eq. exact eq_refl. Qed.
Lemma juncX_sound : LSound juncX.
Proof. intros x y k H. rewrite juncX_eq in H. exact (juncT_sound x y k H). Qed.
(* ---------- the rules, none followed by the fold ---------- *)
Definition vY (g : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : lsmac := liftLRW2 g guard.
Lemma vY_sound g guard : LSound (lin3s15_lift.liftLR g guard) -> LSound (vY g guard).
Proof. intros H x y k E. unfold vY in E. rewrite (liftLRW2_eq g g guard x (fun _ _ => eq_refl)) in E. exact (H x y k E). Qed.
Lemma liftLRW2_g g G1 G2 x : (forall v, G1 v = G2 v) -> liftLRW2 g G1 x = liftLRW2 g G2 x.
Proof.
  intro H. destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR]. unfold liftLRW2. destruct (len2 LL); [|reflexivity].
  destruct (mklmvSW2 _) as [v|]; [|reflexivity]. rewrite H. reflexivity.
Qed.
Definition childY : lsmac := vY (try_childX 4 lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC) childGY.
Lemma childY_sound : LSound childY.
Proof.
  intros x y k E. unfold childY, vY in E. rewrite (liftLRW2_g _ childGY childG x childGY_eq) in E.
  rewrite (liftLRW2_eq (try_child10F_v lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC) _ childG x (fun v c => try_childX_eq _ _ _ _ v c)) in E.
  revert E. apply (lin3s15_lift.liftLR_sound _ _ lin3s6_kd.try_child10 lin3s6_kd.try_child10_sound (fun c v H => try_child10F_v_eq _ _ _ c v H) child10_local).
  intros v c c2 X. apply lin3s15_child.child10_appL.
Qed.

(* the rules without a faster copy, called without the fold *)
(* Place with the word-free budget *)
Local Open Scope N_scope.
Definition placeBY (P : nat) (s G : N) : option N :=
  if s <=? 2 * lin3b1_jump.LpN (S P) then
    let b := bOfY (S P) s in
    if b <=? G then
      let y := (Z.of_N (G - b) - lin3s9_uo.UoQ P - lin3s6_kd.KdC P)%Z in
      if (0 <=? y)%Z then Some (Z.to_N y) else None
    else None
  else None.
Lemma placeBY_eq P s G : placeBY P s G = lin3e12_place.placeB P s G.
Proof.
  unfold placeBY, lin3e12_place.placeB. rewrite bOfY_eq,lin3s9_uo.UoQ_eq.
  cbv zeta. destruct (s <=? _); reflexivity.
Qed.

(* The same placement for both representations. Store a long train as
   one item, and write out the runs of a short train. *)
Definition placed P Y g L0 Rt Z :=
  if (foldMin <=? P - 1)%nat then placeOutT P Y g L0 Rt Z
  else (((C,lin3s3_ret.stackN [2;Y]%N++L0,S1,lin3s17_place.placeRuns P g Rt),Z),[]).
Definition placeMoveY (x : lscfg) : option (lscfg * nat) :=
  match canonArrY x with
  | Some (S P, s, n, G, L0, Rt, Z) =>
    if ((1 <=? P) && (P <=? 70000))%nat then
      match placeBY P s G with
      | Some g => Some (placed P (6 + 3 * s + n) g L0 Rt Z, P)
      | None => None
      end
    else None
  | _ => None
  end.
Lemma placeMoveY_sound x y k : placeMoveY x = Some (y, k) -> sdenL x -[tm]->* sdenL y.
Proof.
  unfold placeMoveY. rewrite canonArrY_eq.
  destruct (lin3s17_cross.canonArrS x) as [[[[[[[[|P] s] n] G] L0] Rt] Z]|] eqn:E; try discriminate.
  destruct ((1 <=? P) && (P <=? 70000))%nat eqn:L; [|discriminate].
  rewrite placeBY_eq. destruct (lin3e12_place.placeB P s G) as [g|] eqn:B; [|discriminate].
  intro H. injection H as <- <-. apply andb_prop in L as [L _]. apply Nat.leb_le in L.
  pose proof (lin3s17_place.place_reaches _ _ _ _ _ _ _ _ _ E L B) as Path.
  unfold placed. destruct (foldMin <=? P - 1)%nat; [rewrite placeT_den|]; exact Path.
Qed.
End lin3z09_eng.
