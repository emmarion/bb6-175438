From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3r20_jumpc lin3s7_blk lin3e15_psi lin3e17_abs lin3e17_val lin3e17_valb lin3e19_step lin3e19_can lin3e22_climb lin3e22_aend lin3e28_cert.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e28_merge lin3e449_stage.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem wide_ex p k0 jw s n (dl : N) Z0 :
  let q := S p in
  let hb := LpN q <? s in
  let rho := if hb then s - LpN q - 1 else s - 1 in
  let T0 := 2 * p4 (S p) - dl in
  let x := 6 * p4 p - dl in
  (2 <= k0)%nat -> (k0 <= jw)%nat -> (2 * k0 + jw <= p)%nat -> 4 * N.of_nat (2 * p + 1) + 7 <= p4 k0 ->
  1 <= rho -> rho < LpN q ->
  (Ev (blkN q rho) - Z.of_N (6 * LpN p - 6) = Z.of_N T0)%Z ->
  dl mod 4 = 0 -> dl <= 6 * p4 p ->
  landF q (Z.of_N T0) = Some Z0 ->
  (x / p4 jw) mod 4 <> 3 -> okW (lowW (4 * x) (jw + 1)) ->
  exists PE rhoE nE, mergeB q s n (6 * LpN p - 4) (dtsN p) = Some (PE, rhoE, nE).
Proof.
  intros q hb rho T0 x Hk0 Hkj Hp Hsz Hr1 Hr2 ET Hd4 Hdl EL0 Hdj Hwj.
  assert (Hp6 : (6 <= p)%nat) by lia.
  set (w := blkN q rho) in *.
  assert (Hw : okG w) by (apply blk_okG; exact Hr2).
  assert (Lw : length w = q) by apply blkN_length.
  assert (Iw : idx w = rho) by (apply idx_blkN; exact Hr2).
  pose proof (LpN_pos p) as HLp. pose proof (p4_pos p) as Hpp.
  assert (Epq : p4 (S p) = 4 * p4 p) by apply pow4_S.
  assert (Epm : p4 p = 4 * p4 (p - 1)).
  { replace p with (S (p - 1)) at 1 by lia. apply pow4_S. }
  pose proof (p4_pos (p - 1)) as Hpm.
  set (T1 := 4 * T0 - 2 * p4 p).
  assert (Hx4 : x mod 4 = 0).
  { unfold x. pose proof (N.div_mod dl 4 ltac:(lia)) as D. rewrite Hd4, N.add_0_r in D. rewrite Epm, D. replace (6 * (4 * p4 (p-1))) with (4 * (6 * p4 (p-1))) by lia.
    apply sub_mod4. rewrite Epm in Hdl. lia. }
  assert (HS : WideStage p x 1 (p - 1) (S q) T1 1).
  { unfold WideStage. split; [lia|]. split; [unfold q; lia|].
    replace (S (p - 1)) with p by lia. replace (S (S (p - 1))) with (S p) by lia.
    change (p4 1) with 4. unfold q. rewrite (pow4_S (S (S p))), (pow4_S (S p)), Epq.
    unfold T1, T0, x. rewrite Epq. revert Hdl Epm Hpm. generalize (p4 p), (p4 (p - 1)). clear. intros Q Q1 Hdl Epm Hpm.
    repeat split; lia. }
  assert (Hk0' : (1 <= k0)%nat) by lia.
  assert (Hwj' : okW (lowW (p4 1 * x) (jw + 1))) by (change (p4 1) with 4; exact Hwj).
  destruct (wide_from p k0 jw 1 x Hk0' Hkj Hp Hsz Hx4 Hdj Hwj' 1 (p - 1) (S q) T1 1 HS ltac:(clear;lia) ltac:(clear -Hp Hkj Hk0;lia))
    as [HC (u0 & Hu0 & EZ)].
  assert (EA : absF q (Ev w) w (6 * LpN p - 4) (dtsN p) = Some ((u0 ++ repCA (k0 - 1)) ++ [pB; pDp; pB], 2)).
  { replace p with (S (p - 1)) at 2 by (clear -Hp6;lia). cbn [dtsN]. rewrite lin3e0_fastphi.LpF_eq. cbn [absF].
    pose proof (LpN_pos (p - 1)) as HL1. pose proof (LpN_S (p - 1)) as HL2. replace (S (p - 1)) with p in HL2 by (clear -Hp6;lia).
    assert (B : ((6 <=? 6 * LpN p - 4) && (4 <=? 6 * LpN (p - 1)))%bool = true)
      by (apply andb_true_intro; split; apply N.leb_le;clear -HL1 HL2;lia).
    rewrite B. replace (6 * LpN p - 4 - 2) with (6 * LpN p - 6) by (clear;lia). rewrite ET, EL0, <- EZ.
    pose proof (LpN_S (p - 2)) as HL3. replace (S (p - 2)) with (p - 1)%nat in HL3 by (clear -Hp6;lia). pose proof (LpN_pos (p - 2)) as HL4.
    apply absF_CL; [clear -Hp6;lia | clear -HL1 HL3 HL4;lia | | exact HC].
    pose proof (six_LpN (p - 1)) as E6. replace (S (p - 1)) with p in E6 by (clear -Hp6;lia).
    unfold T1. assert (Hge : 2 * p4 p <= 4 * T0) by (unfold T0; rewrite Epq; revert Hdl Hpp; generalize (p4 p); clear; intros; lia).
    revert Hge E6 HL1 HL3 HL4. generalize (p4 p), T0, (LpN (p - 1)), (LpN (p - 2)). clear. intros. lia. }
  assert (Hq2 : (2 <= q)%nat) by (unfold q; clear -Hp Hk0 Hkj;lia).
  pose proof (absF_ok (dtsN p) q w (6 * LpN p - 4) _ 2 Hq2 EA) as HA.
  assert (Hi1 : 1 <= idx w) by (rewrite Iw; exact Hr1).
  destruct (abs_run _ _ _ _ _ _ HA hb 0inf (N.to_nat n) 0inf Hw Lw Hq2 Hi1)
    as (KZ & LZ & IZ & EvZ & n1 & Q & _).
  rewrite dtsN_length in LZ. unfold q in LZ.
  assert (Hn1 : 62 <= N.of_nat n1).
  { apply (n1_big p k0 (N.to_nat n) n1 _ _ (6 * LpN p - 4) Hk0 ltac:(clear -Hp Hk0 Hkj;lia) Hsz) with (2 := Q).
    pose proof (cellsW_le3 ((u0 ++ repCA (k0 - 1)) ++ [pB; pDp; pB])) as B. rewrite LZ in B.
    assert (Hnat:N.of_nat (S p + p) = N.of_nat (2 * p + 1)) by (clear;lia). clear -B Hnat;lia. }
  destruct (tail_run p k0 hb u0 n1 4100 0inf 0inf Hk0 Hsz Hu0 LZ Hn1 ltac:(clear;lia)) as (Hu & Lu & HE & _).
  destruct (okGS_complete _ HE) as (l & sl & EK).
  unfold mergeB. cbv zeta. rewrite lin3e0_fastphi.LpF_eq, blkFast_eq. fold q hb rho w.
  assert (Eb : ((2 <=? q)%nat && (1 <=? rho) && (rho <? LpN q))%bool = true).
  { apply andb_true_intro; split; [apply andb_true_intro; split|];
      [apply Nat.leb_le; exact Hq2 | apply N.leb_le; exact Hr1 | apply N.ltb_lt; exact Hr2]. }
  rewrite Eb, EA, (splitB_app _ Hu), EK.
  assert (EnA : n + cellsW w + absQ (6 * LpN p - 4) (dtsN p) - cellsW ((u0 ++ repCA (k0 - 1)) ++ [pB; pDp; pB]) = N.of_nat n1)
    by (clear -Q;lia).
  rewrite EnA.
  assert (Bn : ((2 =? 2) && (62 <=? N.of_nat n1))%bool = true) by (apply andb_true_intro; split; [reflexivity | apply N.leb_le; exact Hn1]).
  rewrite Bn. eexists _, _, _. reflexivity.
Qed.
Lemma wide_facts p dl : dl mod 4 = 0 -> dl <= 6 * p4 p ->
  (2 * p4 (S p) - dl) mod 4 = 0 /\ 2 * p4 (S p) - dl + 4 < p4 (S (S p)).
Proof.
  intros Hd4 Hdl. rewrite (pow4_S (S p)), (pow4_S p). pose proof (p4_pos p) as Hp.
  pose proof (N.div_mod dl 4 ltac:(lia)) as D. rewrite Hd4, N.add_0_r in D. split.
  - rewrite D. replace (2 * (4 * p4 p)) with (4 * (2 * p4 p)) by lia. apply sub_mod4. revert Hdl D Hp. generalize (p4 p). clear. intros. lia.
  - revert Hdl Hp. generalize (p4 p). clear. intros. lia.
Qed.
Theorem wide_exE p k0 jw s n (dl : N) :
  let q := S p in
  let hb := LpN q <? s in
  let rho := if hb then s - LpN q - 1 else s - 1 in
  let T0 := 2 * p4 (S p) - dl in
  let x := 6 * p4 p - dl in
  (2 <= k0)%nat -> (k0 <= jw)%nat -> (2 * k0 + jw <= p)%nat -> 4 * N.of_nat (2 * p + 1) + 7 <= p4 k0 ->
  1 <= rho -> rho < LpN q ->
  (Ev (blkN q rho) - Z.of_N (6 * LpN p - 6) = Z.of_N T0)%Z ->
  dl mod 4 = 0 -> dl <= 6 * p4 p ->
  (T0 + 4) mod 64 = 32 -> okW (lowW (T0 + 4) q) ->
  (x / p4 jw) mod 4 <> 3 -> okW (lowW (4 * x) (jw + 1)) ->
  exists PE rhoE nE, mergeB q s n (6 * LpN p - 4) (dtsN p) = Some (PE, rhoE, nE).
Proof.
  intros q hb rho T0 x Hk0 Hkj Hp Hsz Hr1 Hr2 ET Hd4 Hdl H64 HokT Hdj Hwj.
  destruct (wide_facts p dl Hd4 Hdl) as [HT4 HTlt]. fold T0 in HT4, HTlt.
  pose proof (lowW_split (T0 + 4) (q - 2) 2) as SP. replace (q - 2 + 2)%nat with q in SP by (unfold q; clear -Hp Hk0 Hkj;lia).
  assert (E2 : lowW (T0 + 4) 2 = [pB; pD]).
  { rewrite lin3r20_jumpc.lowW_mod. change (4 ^ N.of_nat 3) with 64. rewrite H64. reflexivity. }
  rewrite E2 in SP. set (u := lowW (4 * ((T0 + 4) / p4 3)) (q - 2)) in *.
  assert (Hu : NF u) by apply NF_lowW.
  rewrite SP in HokT.
  assert (HokE : okG (u ++ [pB; pDp])).
  { apply okW_okG. apply (okW_xfer 1 u Hu [pB; pD] [pB; pDp]); [lia | reflexivity | vm_compute; discriminate | exact HokT |].
    cbn. auto. }
  apply (wide_ex p k0 jw s n dl (u ++ [pC; pB; pB]) Hk0 Hkj Hp Hsz Hr1 Hr2 ET Hd4 Hdl); [|exact Hdj|exact Hwj].
  apply landF_ent; [unfold q; lia | exact HT4 | exact HTlt | exact SP | exact HokE].
Qed.
Theorem wide_exG p k0 jw s n (dl : N) :
  let q := S p in
  let hb := LpN q <? s in
  let rho := if hb then s - LpN q - 1 else s - 1 in
  let T0 := 2 * p4 (S p) - dl in
  let x := 6 * p4 p - dl in
  (2 <= k0)%nat -> (k0 <= jw)%nat -> (2 * k0 + jw <= p)%nat -> 4 * N.of_nat (2 * p + 1) + 7 <= p4 k0 ->
  1 <= rho -> rho < LpN q ->
  (Ev (blkN q rho) - Z.of_N (6 * LpN p - 6) = Z.of_N T0)%Z ->
  dl mod 4 = 0 -> dl <= 6 * p4 p ->
  okW (lowW T0 q) ->
  (x / p4 jw) mod 4 <> 3 -> okW (lowW (4 * x) (jw + 1)) ->
  exists PE rhoE nE, mergeB q s n (6 * LpN p - 4) (dtsN p) = Some (PE, rhoE, nE).
Proof.
  intros q hb rho T0 x Hk0 Hkj Hp Hsz Hr1 Hr2 ET Hd4 Hdl HokT Hdj Hwj.
  destruct (wide_facts p dl Hd4 Hdl) as [HT4 HTlt]. fold T0 in HT4, HTlt.
  apply (wide_ex p k0 jw s n dl (exitW (lowW T0 q)) Hk0 Hkj Hp Hsz Hr1 Hr2 ET Hd4 Hdl); [|exact Hdj|exact Hwj].
  apply landF_gen; [exact HT4 | unfold q; clear - HTlt; lia | exact HokT].
Qed.
