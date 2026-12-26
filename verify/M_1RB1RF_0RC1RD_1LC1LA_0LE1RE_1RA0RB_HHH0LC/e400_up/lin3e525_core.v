From L3 Require lin3e0_fastphi lin3s3_fdesc.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3s7_blk lin3e8_arith lin3e9_unit lin3e9_inv lin3e16_turn lin3e17_val lin3e17_valb lin3e20_asc lin3e27_merge lin3e28_free.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e32_val lin3e503_direct lin3e15_cross lin3e15_ucls lin3e40_cross lin3e40_lvg.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section Direct.
Variable cl : ucl.
Hypothesis C : ClsOb cl.
Variable P : nat.
Hypothesis HP : (4 <= P)%nat.
Let q := S P.
Let PE := (2 * q + 2)%nat.
Let Pc := (2 * P + 3)%nat.
Let P' := (2 * Pc + 3)%nat.
Let A := (128 * 4 ^ Z.of_nat P)%Z.
Let L6 := (6 * lin3e0_fastphi.LpF P)%N.
Variables K D0 : Z.
Hypothesis HK : K = KR P.
Hypothesis HD : D0 = (2 * 4 ^ Z.of_nat (S P) - (K + Cw q true) + Z.of_N (6 * LpN P - 6))%Z.
Hypothesis Hhbc : (psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q)
                   + 96 + 4 ^ Z.of_nat P - D0 < K)%Z.
Lemma pattern_merge gs s n G : (s <= 2 * LpN (S P))%N ->
  CrossG [cl] P (Z.of_N G - Z.of_N (bOf (S P) s)) (gs ++ [L6]) ->
  let r := (Z.of_N G - Z.of_N (bOf (S P) s))%Z in
  let rl := rAt K r (map gz gs) in
  (0 <= D0 + 4 * rl <= 4 ^ Z.of_nat P)%Z -> merge_test P D0 rl ->
  exists Bs s1 n1 rhoE nE, Crosses P s n G (gs ++ [L6]) Bs s1 n1 (L6 - ue cl) /\
    mergeB (S P) s1 n1 (L6 - ue cl) (dtsN P) = Some (PE, rhoE, nE) /\
    (3 * Z.of_N rhoE + Z.of_N nE + 3 = (A + 1) * rl + OGc q K true)%Z /\
    (psi (FE PE tE) rhoE = A * rl + PEc q K true)%Z /\
    map Z.of_N (rev Bs) = Z.of_N (6 + 3 * s + n) :: map (fun x => K + 6 - 3 * x)%Z (removelast (trR K r (map gz gs))).
Proof.
  intros Hs HCZ r rl Hband Hres.
  assert (HP1 : (1 <= P)%nat) by (clear - HP; lia).
  destruct C as (OK & Run & Bound).
  destruct (crossU_last cl P gs L6 s n G OK Run ltac:(lia) HP1 Hs HCZ) as (Bs & s1 & n1 & HX & Hs1 & ERe & EU & EBl).
  cbv zeta in ERe, EU, EBl. rewrite <- (KR_KU P HP1), <- HK in EBl. rewrite <- HK in ERe, EU. fold r in ERe, EU, EBl. fold rl in ERe, EU.
  assert (HL6:(126<=6*LpN P)%N) by (clear - HP;destruct P as [|[|p]];[lia|lia|];rewrite !LpN_S;pose proof (LpN_pos p);lia). assert (EL6 : L6 = (6 * LpN P)%N) by (unfold L6; rewrite lin3e0_fastphi.LpF_eq; reflexivity).
  unfold gz in ERe.
  assert (Hb : (Z.of_N (bOf q s1) + (6 * Z.of_N (LpN P) - 4 - Z.of_N (L6 - ue cl)) = K - 4 * rl)%Z).
  { unfold q. revert ERe. rewrite EL6. generalize (bOf (S P) s1). revert HL6. generalize (LpN P). clear. intros. lia. }
  assert (Hhb : (psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q) < Z.of_N (bOf q s1))%Z).
  { revert Bound Hhbc Hband Hb. rewrite EL6. revert HL6.
    generalize (ue cl), (psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q))%Z,
      (4 ^ Z.of_nat P)%Z, D0, K, (bOf q s1), (LpN P). clear. intros. lia. }
  assert (HG6 : (6 <= L6 - ue cl)%N) by (rewrite EL6; clear - Bound HL6; lia).
  destruct (proj2 (paid_test P s1 n1 (L6-ue cl) K rl D0 HP Hs1 HG6 HD Hb Hhb) Hres)
   as (PE1 & rhoE & nE & EM).
  assert (Ep:(q-1)%nat=P) by (unfold q;lia).
  assert (EW:mergeB q s1 n1 (L6-ue cl) (dtsN (q-1))=Some (PE1,rhoE,nE)) by (rewrite Ep;exact EM).
  assert (Hb':(Z.of_N (bOf q s1)+(6*Z.of_N (LpN (q-1))-4-Z.of_N (L6-ue cl))=K-4*rl)%Z)
    by (rewrite Ep;exact Hb).
  destruct (mergeG_bOf q s1 n1 (L6-ue cl) PE1 rhoE nE K rl EW Hb' EU) as (EP & OG & PEv).
  cbv zeta in OG,PEv. rewrite Ep in OG,PEv.
  pose proof (bOf_psi q s1 Hs1) as X0.
  destruct (rho_range q s1 Hs1 ltac:(clear - X0 Hhb;lia)) as (Hi & _).
  rewrite Hi in OG,PEv. subst PE1.
  exists Bs,s1,n1,rhoE,nE. split;[exact HX|]. split;[exact EM|].
  exact (conj OG (conj PEv EBl)).
Qed.
End Direct.
