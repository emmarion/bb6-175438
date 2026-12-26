From L3 Require lin3e0_fastphi lin3s3_fdesc.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3m3_child lin3r13_psi lin3e8_arith lin3e9_unit lin3e9_inv lin3e16_child lin3e16_turn lin3e17_val lin3e17_valb lin3e19_cert lin3e20_zone lin3e27_merge lin3e27_law lin3e28_merge lin3e28_cert lin3e30_carry lin3e30_lv2 lin3e32_lv2 lin3e15_ucls lin3e15_cross.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e40_cross lin3e272_gate lin3e36_deb.
Unset Lia Cache.
Unset Nia Cache.
Definition gate n a j k y := winC n a j k y || frozenGate n a j k y.
Lemma gate_sound P n rho g Y a j k :
 n=S P -> (2<=P)%nat -> (rho<LpN n)%N -> (4<=g)%N ->
 (psi (FE n tE) rho-Z.of_N g+(4*Z.of_nat n+8)=Y)%Z ->
 (0<=Y)%Z -> (2*Y<=5*4^Z.of_nat n)%Z ->
 gate n a j k (Z.to_N Y mod 4^N.of_nat (S j))=true ->
 exists ct sf inc, childChk P rho g ct=Some ((2*P+3)%nat,sf,4%nat,inc,debc P) /\
 (sf<=2*LpN (2*P+3))%N.
Proof.
 intros -> L R G E B T W. apply orb_true_iff in W.
 destruct (debB_spec P (debB_all P ltac:(lia))) as (y & D & A).
 assert (U:(2*Z.to_N Y<=5*4^N.of_nat (S P))%N).
 { apply N2Z.inj_le. rewrite !N2Z.inj_mul,Z2N.id by exact B.
   rewrite N2Z.inj_pow,nat_N_Z. exact T. }
 assert (V:Z.of_N (Z.to_N Y)=(psi (FE (S P) tE) rho-Z.of_N g+(4*Z.of_nat (S P)+8))%Z).
 { rewrite Z2N.id by exact B. symmetry. exact E. }
 destruct W as [W|W].
 - exact (cert_numC P rho g _ y (Z.to_N Y) a j k L ltac:(lia) G D A V U W).
 - exact (gate_child P rho g _ y (Z.to_N Y) a j k L ltac:(lia) G D A V U W).
Qed.
Section LvU.
Variable cl : ucl.
Hypothesis Hok : uOK cl = true.
Hypothesis Hrun : URun cl.
Hypothesis He : (ue cl <= 100)%N.
Let He4 : (ue cl <= 4096)%N. Proof. clear - He. lia. Qed.
Variable P : nat.
Hypothesis HP : (2 <= P)%nat.
Let q := S P.
Let PE := (2 * q + 2)%nat.
Let Pc := (2 * P + 3)%nat.
Let P' := (2 * Pc + 3)%nat.
Let A := (128 * 4 ^ Z.of_nat P)%Z.
Let L6 := (6 * lin3e0_fastphi.LpF P)%N.
Variables (ent : bool) (k0 jw : nat) (c : Z).
Variables K D0 : Z.
Hypothesis HK : K = KR P.
Hypothesis HD : D0 = (2 * 4 ^ Z.of_nat (S P) - (K + Cw q true) + Z.of_N (6 * LpN P - 6))%Z.
Hypothesis Hwin : mwin ent P k0 jw (Z.to_N ((D0 + 4 * c) mod 4 ^ Z.of_nat (S (S jw)))) = true.
Hypothesis Hhbc : (psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q)
                   + 96 + 4 ^ Z.of_nat P - D0 < K)%Z.
Theorem carry_merge X r gs g gf z (kc0 jc kk : nat) Y1 z' :
  CrossG [cl] P r (gs ++ [L6]) ->
  let rl := rAt K r (map gz gs) in
  (0 <= D0 + 4 * rl <= 4 ^ Z.of_nat P)%Z -> (rl mod 4 ^ Z.of_nat (S jw) = c)%Z -> (4100 <= g)%N ->
  let psiEd := (A * rl + PEc q K true)%Z in
  let Yz := (psiEd - (Z.of_N g - 4) + (4 * Z.of_nat PE + 8))%Z in
  (0 <= Yz)%Z -> (2 * Yz <= 5 * 4 ^ Z.of_nat PE)%Z ->
  gate PE kc0 jc kk (Z.to_N Yz mod 4 ^ N.of_nat (S jc)) = true ->
  let y := (Z.of_N gf - Z.of_nat (debc Pc) - U16' P)%Z in
  (0 <= y)%Z -> (0 <= U16' P)%Z ->
  let Psi15 := (CD P - 30 * FF Pc * (psiEd - (Z.of_N g - 4)))%Z in
  forall X2 b2 : Z,
  (15 * (X2 - 6) = Psi15 + 15 * ((A + 1) * rl + OGc q K true - 3 - psiEd + (Z.of_N g - 4))
                   + 5 * (2 * FF Pc + 12 * Z.of_nat Pc + 55))%Z ->
  (15 * b2 = Psi15 - 15 * psi (FO P' tE) 0 + 15 * (Z.of_nat (lin3s3_fdesc.usedEndF P' t1) + Z.of_nat (cQ P')))%Z ->
  AscV (Pnx P) X2 (y - b2) z Y1 z' -> (2 <= Y1)%N ->
  AscV P X r ((gs ++ [L6], Some g, Some gf) :: z) (Z.to_N X)
       ((map (fun x => Z.to_N (K + 4 - 3 * x)) (removelast (trR K r (map gz gs))) ++ [(Y1 - 2)%N], None, None) :: z').
Proof.
  intros HCZ rl Hband Hres Hg psiEd Yz HY0 HY5 HWc y Hy HU0' Psi15 X2 b2 EX2 Eb2 HAV HY1 s n G Hs EX EG.
  assert (HP1 : (1 <= P)%nat) by (clear - HP; lia).
  assert (Er : (Z.of_N G - Z.of_N (bOf (S P) s))%Z = r) by (clear - EG; lia).
  rewrite <- Er in HCZ.
  pose proof (mergeU_core cl Hok Hrun He P HP ent k0 jw c K D0 HK HD Hwin Hhbc gs s n G Hs HCZ) as MC. cbv zeta in MC. rewrite Er in MC. fold q PE A L6 in MC.
  destruct (MC Hband Hres) as (Bs & s1 & n1 & rhoE & nE & HX & EM & OG & PEv & EBl). clear MC.
  fold rl in OG, PEv. fold psiEd in PEv.
  destruct (mergeB_ok q s1 n1 _ _ PE rhoE nE 4100 0inf 0inf EM ltac:(clear; lia)) as (_ & HrE & _).
  assert (EPE : PE = S Pc) by (unfold PE, Pc, q; clear; lia).
  assert (Hg4 : (8 <= g)%N) by (clear - Hg; lia).
  assert (Eg4 : Z.of_N (g - 4) = (Z.of_N g - 4)%Z) by (clear - Hg4; lia).
  destruct (gate_sound Pc PE rhoE (g-4)%N Yz kc0 jc kk EPE
    ltac:(unfold Pc; clear;lia) HrE ltac:(clear - Hg4;lia)
    ltac:(unfold Yz;rewrite PEv,Eg4;reflexivity) HY0 HY5 HWc) as (ct & s2 & inc & HC & Hs2).
  fold P' in HC, Hs2.
  destruct (child_value _ _ _ _ _ _ _ _ _ HC Hs2) as (_ & EV & EI). rewrite <- EPE in EV, EI.
  change (Z.of_nat 4) with 4%Z in EV, EI.
  pose proof (bOf_psi P' s2 Hs2) as EB2.
  pose proof (psiE_cells PE rhoE) as EcE. pose proof (psiO_cells P' s2) as EcO.
  assert (ECD : CD P = (22 * FF Pc ^ 2 - 120 * (Z.of_nat Pc + 3) * (FF Pc + 1) - 127)%Z) by reflexivity.
  assert (E15 : (15 * psi (FO P' tE) s2 = Psi15)%Z).
  { unfold Psi15. rewrite ECD, EV, PEv, Eg4. ring. }
  assert (EXa : Z.of_N (6 + 3 * s2 + (inc + nE)) = X2).
  { rewrite PEv in EcE. rewrite Eg4 in EI.
    revert EX2 E15 EI EcE EcO OG. unfold Psi15.
    generalize (CD P), (FF Pc), (psi (FO P' tE) s2), (cO P' s2), (cE PE rhoE), ((A + 1) * rl)%Z, (OGc q K true), psiEd, (Z.of_nat Pc).
    clear. intros. lia. }
  assert (Eba : Z.of_N (bOf P' s2) = b2).
  { revert Eb2 E15 EB2. unfold Psi15.
    generalize (CD P), (FF Pc), (psi (FO P' tE) s2), (psi (FO P' tE) 0), psiEd, (bOf P' s2),
      (Z.of_nat (lin3s3_fdesc.usedEndF P' t1)), (Z.of_nat (cQ P')). clear. intros. lia. }
  assert (EP' : P' = S (Pnx P)) by (unfold P', Pc, Pnx; clear; lia).
  assert (HAR : AscR (Pnx P) s2 (inc + nE)%N (Z.to_N y) z Y1 z').
  { apply HAV; [rewrite <- EP'; exact Hs2|exact EXa|]. rewrite <- EP', Eba, Z2N.id by exact Hy. clear. lia. }
  assert (EPS : PE = S (2 * P + 3)) by (unfold PE, q; clear; lia).
  assert (EM1 : mergeB (S P) s1 n1 (L6 - ue cl) (dtsN P) = Some (S (2 * P + 3), rhoE, nE)) by (rewrite <- EPS; exact EM).
  assert (HC1 : childChk (2 * P + 3) rhoE (g - 4) ct = Some (S (Pnx P), s2, 4%nat, inc, debc Pc)) by (rewrite <- EP'; exact HC).
  pose proof (ascR_carry P s n G (gs ++ [L6]) g gf z Bs s1 n1 (L6 - ue cl) rhoE nE ct s2 inc (debc Pc) Y1 z'
                HP1 HX EM1 Hg HC1 Hy HU0' HAR) as HA.
  assert (EBl' : map Z.of_N (rev Bs) ++ [Z.of_N Y1] =
                 X :: (map (fun x => K + 6 - 3 * x)%Z (removelast (trR K r (map gz gs))) ++ [Z.of_N Y1])).
  { rewrite EBl, EX. reflexivity. }
  destruct (newGs_vals Bs Y1 _ _ EBl') as [F1 F2].
  rewrite F2, map_app, map_map in HA. cbn [map] in HA.
  assert (EF : fst (newGs Bs Y1) = Z.to_N X) by (rewrite <- F1, N2Z.id; reflexivity).
  rewrite EF in HA.
  assert (EMp : map (fun x : Z => Z.to_N (K + 6 - 3 * x - 2)) (removelast (trR K r (map gz gs))) =
                map (fun x : Z => Z.to_N (K + 4 - 3 * x)) (removelast (trR K r (map gz gs)))).
  { apply map_ext. intro x. f_equal. lia. }
  rewrite EMp in HA.
  assert (E1 : Z.to_N (Z.of_N Y1 - 2) = (Y1 - 2)%N) by (clear - HY1; lia).
  rewrite E1 in HA. exact HA.
Qed.
End LvU.
