From L3 Require lin3e0_fastphi lin3s3_fdesc.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3r14_win lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi lin3e16_turn lin3e17_abs lin3e17_val lin3e17_valb lin3e19_step lin3e19_can lin3e22_climb lin3e22_aend lin3e27_merge lin3e28_crit lin3e28_cert lin3e28_merge lin3e28_free lin3e32_val.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem mergeG_ex p k0 jw s n G (dl : N) Z0 :
  let q := S p in
  let hb := LpN q <? s in
  let rho := if hb then s - LpN q - 1 else s - 1 in
  let T0 := 2 * p4 (S p) - dl in
  let x := p4 p - dl in
  (2 <= k0)%nat -> (k0 <= jw)%nat -> (2 * k0 + jw <= p)%nat -> 4 * N.of_nat (2 * p + 1) + 7 <= p4 k0 ->
  1 <= rho -> rho < LpN q -> 6 <= G ->
  (Ev (blkN q rho) - Z.of_N (G - 2) = Z.of_N T0)%Z ->
  dl mod 4 = 0 -> dl <= p4 p ->
  landF q (Z.of_N T0) = Some Z0 ->
  (x / p4 jw) mod 4 <> 3 -> okW (lowW (4 * x) (jw + 1)) ->
  exists PE rhoE nE, mergeB q s n G (dtsN p) = Some (PE, rhoE, nE).
Proof.
  intros q hb rho T0 x Hk0 Hkj Hp Hsz Hr1 Hr2 HG6 ET Hd4 Hdl EL0 Hdj Hwj.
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
  { unfold x. pose proof (N.div_mod dl 4 ltac:(lia)) as D. rewrite Hd4, N.add_0_r in D. rewrite Epm, D.
    apply sub_mod4. rewrite Epm in Hdl. (clear - D Epm Epq HG6 Hd4 Hdj Hdl Hp6 T0 x; lia). }
  assert (HS : Stage p x 1 (p - 1) (S q) T1 6).
  { unfold Stage. split; [(clear - Epm Epq HG6 Hd4 Hdj Hdl Hp6 Hx4 T0 x; lia)|]. split; [unfold q; lia|].
    replace (S (p - 1)) with p by (clear - Epm Epq HG6 Hd4 Hdj Hdl Hp6 Hx4 T0 x; lia). replace (S (S (p - 1))) with (S p) by (clear - Epm Epq HG6 Hd4 Hdj Hdl Hp6 Hx4 T0 x; lia).
    change (p4 1) with 4. unfold q. rewrite (pow4_S (S (S p))), (pow4_S (S p)), Epq.
    unfold T1, T0, x. rewrite Epq. revert Hdl Epm Hpm. generalize (p4 p), (p4 (p - 1)). clear. intros Q Q1 Hdl Epm Hpm.
    repeat split; lia. }
  assert (Hk0' : (1 <= k0)%nat) by lia.
  assert (Hwj' : okW (lowW (p4 1 * x) (jw + 1))) by (change (p4 1) with 4; exact Hwj).
  destruct (cl_from p k0 jw 1 x Hk0' Hkj Hp Hsz Hx4 Hdj Hwj' 1 (p - 1) (S q) T1 6 HS ltac:((clear; lia)) ltac:((clear - Epm Epq HG6 Hd4 Hdj Hdl Hkj Hp Hp6 Hx4 T0 x; lia)))
    as [HC (u0 & Hu0 & EZ)].
  assert (EA : absF q (Ev w) w G (dtsN p) = Some ((u0 ++ repCA (k0 - 1)) ++ [pB; pDp; pB], 2)).
  { assert (Ed : dtsN p = 6 * lin3e0_fastphi.LpF (p - 1) :: dtsN (p - 1)) by (replace p with (S (p - 1)) at 1 by (clear - Epm Epq HG6 Hd4 Hdj Hdl Hp6 Hx4 T0 x; lia); reflexivity).
    rewrite Ed. rewrite lin3e0_fastphi.LpF_eq. cbn [absF].
    pose proof (LpN_pos (p - 1)) as HL1. pose proof (LpN_S (p - 1)) as HL2. replace (S (p - 1)) with p in HL2 by (clear - Epm Epq HG6 Hd4 Hdj Hdl Hp6 Hx4 T0 x; lia).
    assert (B : ((6 <=? G) && (4 <=? 6 * LpN (p - 1)))%bool = true)
      by (apply andb_true_intro; split; apply N.leb_le; (first [clear - Epm Epq HG6 HL1 Hd4 Hdj Hdl Hp6 Hx4 T0 x; lia | clear - HG6; lia | lia])).
    rewrite B. rewrite ET, EL0, <- EZ.
    pose proof (LpN_S (p - 2)) as HL3. replace (S (p - 2)) with (p - 1)%nat in HL3 by (clear - Epm Epq HG6 Hd4 Hdj Hdl Hp6 Hx4 T0 x; lia). pose proof (LpN_pos (p - 2)) as HL4.
    apply absF_CL; [(clear - Epm Epq HG6 Hd4 Hdj Hdl Hp6 Hx4 T0 x; lia) | (clear - Epm Epq HG6 HL1 HL3 HL4 Hd4 Hdj Hdl Hp6 Hx4 T0 x; lia) | | exact HC].
    pose proof (six_LpN (p - 1)) as E6. replace (S (p - 1)) with p in E6 by (clear - E6 Epm Epq HG6 HL3 Hd4 Hdj Hdl Hp6 Hx4 T0 T1 x; lia).
    unfold T1. assert (Hge : 2 * p4 p <= 4 * T0) by (unfold T0; rewrite Epq; revert Hdl Hpp; generalize (p4 p); clear; intros; lia).
    revert Hge E6 HL1 HL3 HL4. generalize (p4 p), T0, (LpN (p - 1)), (LpN (p - 2)). clear. intros. lia. }
  assert (Hq2 : (2 <= q)%nat) by (unfold q; lia).
  pose proof (absF_ok (dtsN p) q w G _ 2 Hq2 EA) as HA.
  assert (Hi1 : 1 <= idx w) by (rewrite Iw; exact Hr1).
  destruct (abs_run _ _ _ _ _ _ HA hb 0inf (N.to_nat n) 0inf Hw Lw Hq2 Hi1)
    as (KZ & LZ & IZ & EvZ & n1 & Q & _).
  rewrite dtsN_length in LZ. unfold q in LZ.
  assert (Hn1 : 62 <= N.of_nat n1).
  { apply (n1_big p k0 (N.to_nat n) n1 _ _ G Hk0 ltac:((clear - Epm Epq HG6 Hd4 Hdj Hdl Hkj Hp Hp6 Hx4 T0 x; lia)) Hsz) with (2 := Q).
    pose proof (cellsW_le3 ((u0 ++ repCA (k0 - 1)) ++ [pB; pDp; pB])) as B. rewrite LZ in B.
    assert (N.of_nat (S p + p) = N.of_nat (2 * p + 1)) by lia. lia. }
  destruct (tail_run p k0 hb u0 n1 4100 0inf 0inf Hk0 Hsz Hu0 LZ Hn1 ltac:(lia)) as (Hu & Lu & HE & _).
  destruct (okGS_complete _ HE) as (l & sl & EK).
  unfold mergeB. cbv zeta. rewrite lin3e0_fastphi.LpF_eq, blkFast_eq. fold q hb rho w.
  assert (Eb : ((2 <=? q)%nat && (1 <=? rho) && (rho <? LpN q))%bool = true).
  { apply andb_true_intro; split; [apply andb_true_intro; split|];
      [apply Nat.leb_le; unfold q; lia | apply N.leb_le; exact Hr1 | apply N.ltb_lt; exact Hr2]. }
  rewrite Eb, EA, (splitB_app _ Hu), EK.
  assert (EnA : n + cellsW w + absQ G (dtsN p) - cellsW ((u0 ++ repCA (k0 - 1)) ++ [pB; pDp; pB]) = N.of_nat n1)
    by (clear - Epm Epq HG6 Hd4 Hdj Hdl Hn1 Hp6 Hx4 Q T0 w x; lia).
  rewrite EnA.
  assert (Bn : ((2 =? 2) && (62 <=? N.of_nat n1))%bool = true) by (apply andb_true_intro; split; [reflexivity | apply N.leb_le; exact Hn1]).
  rewrite Bn. eexists _, _, _. reflexivity.
Qed.
Theorem mergeG_exE p k0 jw s n G (dl : N) :
  let q := S p in
  let hb := LpN q <? s in
  let rho := if hb then s - LpN q - 1 else s - 1 in
  let T0 := 2 * p4 (S p) - dl in
  let x := p4 p - dl in
  (2 <= k0)%nat -> (k0 <= jw)%nat -> (2 * k0 + jw <= p)%nat -> 4 * N.of_nat (2 * p + 1) + 7 <= p4 k0 ->
  1 <= rho -> rho < LpN q -> 6 <= G ->
  (Ev (blkN q rho) - Z.of_N (G - 2) = Z.of_N T0)%Z ->
  dl mod 4 = 0 -> dl <= p4 p ->
  (T0 + 4) mod 64 = 32 -> okW (lowW (T0 + 4) q) ->
  (x / p4 jw) mod 4 <> 3 -> okW (lowW (4 * x) (jw + 1)) ->
  exists PE rhoE nE, mergeB q s n G (dtsN p) = Some (PE, rhoE, nE).
Proof.
  intros q hb rho T0 x Hk0 Hkj Hp Hsz Hr1 Hr2 HG6 ET Hd4 Hdl H64 HokT Hdj Hwj.
  destruct (T0_facts p dl Hd4 Hdl) as [HT4 HTlt]. fold T0 in HT4, HTlt.
  pose proof (lowW_split (T0 + 4) (q - 2) 2) as SP. replace (q - 2 + 2)%nat with q in SP by (unfold q; (clear - H64 HG6 Hdj Hk0 Hkj Hp T0 x; lia)).
  assert (E2 : lowW (T0 + 4) 2 = [pB; pD]).
  { rewrite lin3r20_jumpc.lowW_mod. change (4 ^ N.of_nat 3) with 64. rewrite H64. reflexivity. }
  rewrite E2 in SP. set (u := lowW (4 * ((T0 + 4) / p4 3)) (q - 2)) in *.
  assert (Hu : NF u) by apply NF_lowW.
  rewrite SP in HokT.
  assert (HokE : okG (u ++ [pB; pDp])).
  { apply okW_okG. apply (okW_xfer 1 u Hu [pB; pD] [pB; pDp]); [lia | reflexivity | vm_compute; discriminate | exact HokT |].
    cbn. auto. }
  apply (mergeG_ex p k0 jw s n G dl (u ++ [pC; pB; pB]) Hk0 Hkj Hp Hsz Hr1 Hr2 HG6 ET Hd4 Hdl); [|exact Hdj|exact Hwj].
  apply landF_ent; [unfold q; (clear - H64 HG6 Hdj Hk0 Hkj Hp T0 x; lia) | exact HT4 | exact HTlt | exact SP | exact HokE].
Qed.
Theorem mergeG_exG p k0 jw s n G (dl : N) :
  let q := S p in
  let hb := LpN q <? s in
  let rho := if hb then s - LpN q - 1 else s - 1 in
  let T0 := 2 * p4 (S p) - dl in
  let x := p4 p - dl in
  (2 <= k0)%nat -> (k0 <= jw)%nat -> (2 * k0 + jw <= p)%nat -> 4 * N.of_nat (2 * p + 1) + 7 <= p4 k0 ->
  1 <= rho -> rho < LpN q -> 6 <= G ->
  (Ev (blkN q rho) - Z.of_N (G - 2) = Z.of_N T0)%Z ->
  dl mod 4 = 0 -> dl <= p4 p ->
  okW (lowW T0 q) ->
  (x / p4 jw) mod 4 <> 3 -> okW (lowW (4 * x) (jw + 1)) ->
  exists PE rhoE nE, mergeB q s n G (dtsN p) = Some (PE, rhoE, nE).
Proof.
  intros q hb rho T0 x Hk0 Hkj Hp Hsz Hr1 Hr2 HG6 ET Hd4 Hdl HokT Hdj Hwj.
  destruct (T0_facts p dl Hd4 Hdl) as [HT4 HTlt]. fold T0 in HT4, HTlt.
  apply (mergeG_ex p k0 jw s n G dl (exitW (lowW T0 q)) Hk0 Hkj Hp Hsz Hr1 Hr2 HG6 ET Hd4 Hdl); [|exact Hdj|exact Hwj].
  apply landF_gen; [exact HT4 | unfold q; clear - HTlt; lia | exact HokT].
Qed.
Theorem mergeG_win ent p k0 jw s n G (dl : N) :
  let q := S p in
  let hb := LpN q <? s in
  let rho := if hb then s - LpN q - 1 else s - 1 in
  1 <= rho -> rho < LpN q -> 6 <= G ->
  (Ev (blkN q rho) - Z.of_N (G - 2) = Z.of_N (2 * p4 (S p) - dl))%Z ->
  dl <= p4 p -> mwin ent p k0 jw (dl mod p4 (S (S jw))) = true ->
  exists PE rhoE nE, mergeB q s n G (dtsN p) = Some (PE, rhoE, nE).
Proof.
  intros q hb rho Hr1 Hr2 HG6 ET Hdl HW. unfold mwin in HW. cbv zeta in HW.
  set (M := p4 (S (S jw))) in *. set (dm := dl mod M) in *.
  apply andb_prop in HW as [HW Hwx]. apply andb_prop in HW as [HW Hdx]. apply andb_prop in HW as [HW Hent].
  apply andb_prop in HW as [HW Hd0]. apply andb_prop in HW as [HW Hd4]. apply andb_prop in HW as [HW Hsz].
  apply andb_prop in HW as [HW Hp]. apply andb_prop in HW as [Hk0 Hkj].
  apply Nat.leb_le in Hk0, Hkj, Hp. apply N.leb_le in Hsz. apply N.eqb_eq in Hd4.
  apply negb_true_iff, N.eqb_neq in Hd0, Hdx.
  assert (HM : M <> 0) by (unfold M; pose proof (p4_pos (S (S jw))); lia).
  assert (Hdm : dm < M) by (apply N.mod_lt; exact HM).
  pose proof (N.div_mod dl M HM) as DM. fold dm in DM.
  destruct (p4_div (S (S jw)) p ltac:(clear - Hp; lia)) as [a Ea]. fold M in Ea.
  assert (Hd4' : dl mod 4 = 0).
  { rewrite <- Hd4. unfold dm, M. symmetry. rewrite (pow4_S (S jw)). apply mod_mod_mul. discriminate. }
  set (T0 := 2 * p4 (S p) - dl). set (x := p4 p - dl).
  assert (H1dm : 1 <= dm) by (revert Hd0; generalize dm; clear; intros; lia).
  assert (Hdl' : dl <= a * M) by (rewrite <- Ea; exact Hdl).
  assert (HM4 : 4 <= M).
  { unfold M. rewrite (pow4_S (S jw)). pose proof (p4_pos (S jw)) as Hq. revert Hq. generalize (p4 (S jw)). clear. intros. lia. }
  destruct (win_mods M a dl HM Hdl' H1dm) as (Ex0 & Et00 & Et4). specialize (Et4 HM4). fold dm in Ex0, Et00, Et4.
  assert (E8 : 2 * p4 (S p) = 8 * a * M).
  { rewrite (pow4_S p), Ea. ring. }
  assert (Ex : x mod M = (M - dm) mod M) by (unfold x; rewrite Ea; exact Ex0).
  assert (Et : ent = true -> (T0 + 4) mod M = (M + 4 - dm) mod M) by (intros _; unfold T0; rewrite E8; exact Et4).
  assert (Et0 : T0 mod M = (M - dm) mod M) by (unfold T0; rewrite E8; exact Et00).
  rewrite <- Ex in Hdx, Hwx. unfold M in Hdx, Hwx.
  rewrite (digit_mod x jw (S (S jw)) ltac:(clear; lia)) in Hdx.
  assert (Hwj : okW (lowW (4 * x) (jw + 1))).
  { apply okb_ok in Hwx. replace (jw + 1)%nat with (S jw) in * by (clear; lia).
    rewrite lin3r20_jumpc.lowW_mod in Hwx |- *. rewrite N.Div0.mul_mod_idemp_r in Hwx. exact Hwx. }
  assert (Hp' : (2 * k0 + jw <= p)%nat) by (clear - Hp; lia).
  assert (Hjq : (S jw <= S p)%nat) by (clear - Hp; lia).
  destruct ent.
  - apply andb_prop in Hent as [H64 Hcr]. apply N.eqb_eq in H64.
    rewrite <- (Et eq_refl) in H64, Hcr.
    destruct (crB4_spec _ _ _ Hcr) as [Hw1 Hc1]. unfold M in Hw1, Hc1. rewrite <- lin3r20_jumpc.lowW_mod in Hw1, Hc1.
    assert (E64 : (T0 + 4) mod 64 = 32).
    { rewrite <- H64. symmetry. unfold M. replace (p4 (S (S jw))) with (64 * p4 (jw - 1)).
      - apply mod_mod_mul. discriminate.
      - change 64 with (p4 3). rewrite <- p4_add. f_equal. f_equal. clear - Hk0 Hkj. lia. }
    exact (mergeG_exE p k0 jw s n G dl Hk0 Hkj Hp' Hsz Hr1 Hr2 HG6 ET Hd4' Hdl E64 (okW_win (T0 + 4) (S p) (S jw) Hjq Hw1 Hc1) Hdx Hwj).
  - rewrite <- Et0 in Hent.
    destruct (crB4_spec _ _ _ Hent) as [Hw1 Hc1]. unfold M in Hw1, Hc1. rewrite <- lin3r20_jumpc.lowW_mod in Hw1, Hc1.
    exact (mergeG_exG p k0 jw s n G dl Hk0 Hkj Hp' Hsz Hr1 Hr2 HG6 ET Hd4' Hdl (okW_win T0 (S p) (S jw) Hjq Hw1 Hc1) Hdx Hwj).
Qed.
Theorem mergeG_res ent p k0 jw s n G (K r c : Z) :
  let q := S p in
  let hb := LpN q <? s in
  let rho := if hb then s - LpN q - 1 else s - 1 in
  let D0 := (2 * 4 ^ Z.of_nat (S p) - (K + Cw q hb) + Z.of_N (6 * LpN p - 6))%Z in
  1 <= rho -> rho < LpN q -> 6 <= G ->
  (Z.of_N (bOf q s) + (6 * Z.of_N (LpN p) - 4 - Z.of_N G) = K - 4 * r)%Z ->
  (0 <= D0 + 4 * r <= 4 ^ Z.of_nat p)%Z -> (r mod 4 ^ Z.of_nat (S jw) = c)%Z ->
  mwin ent p k0 jw (Z.to_N ((D0 + 4 * c) mod 4 ^ Z.of_nat (S (S jw)))) = true ->
  exists PE rhoE nE, mergeB q s n G (dtsN p) = Some (PE, rhoE, nE).
Proof.
  intros q hb rho D0 Hr1 Hr2 HG6 Hb [Hd1 Hd2] Hres HW.
  pose proof (entry_Ev q s (Z.of_N (bOf q s)) 0 Hr1 Hr2 ltac:(clear; lia)) as EE. pose proof (LpN_pos p) as HLp. fold hb rho in EE.
  assert (EpN : Z.of_N (p4 p) = (4 ^ Z.of_nat p)%Z) by (rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  assert (EpN1 : Z.of_N (p4 (S p)) = (4 ^ Z.of_nat (S p))%Z) by (rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  assert (Hpz : (0 < 4 ^ Z.of_nat p)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (Epz : (4 ^ Z.of_nat (S p) = 4 * 4 ^ Z.of_nat p)%Z) by (rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; reflexivity).
  apply (mergeG_win ent p k0 jw s n G (Z.to_N (D0 + 4 * r)) Hr1 Hr2 HG6).
  - assert (GG : (Ev (blkN q rho) - Z.of_N (G - 2) = Z.of_N (2 * p4 (S p) - Z.to_N (D0 + 4 * r)))%Z).
    { rewrite EE. revert Hd1 Hd2 Hpz Epz EpN EpN1 Hb HG6 HLp. unfold D0.
      generalize (Cw q hb), (4 ^ Z.of_nat p)%Z, (4 ^ Z.of_nat (S p))%Z, (p4 p), (p4 (S p)), (bOf q s), (LpN p).
      clear. intros. lia. }
    exact GG.
  - revert Hd1 Hd2 EpN. generalize (D0 + 4 * r)%Z, (4 ^ Z.of_nat p)%Z, (p4 p). clear. intros. lia.
  - assert (Hm : (0 < 4 ^ Z.of_nat (S jw))%Z) by (apply Z.pow_pos_nonneg; lia).
    assert (EM : (4 ^ Z.of_nat (S (S jw)) = 4 * 4 ^ Z.of_nat (S jw))%Z) by (rewrite (Nat2Z.inj_succ (S jw)), Z.pow_succ_r by lia; reflexivity).
    assert (EW : Z.to_N (D0 + 4 * r) mod p4 (S (S jw)) = Z.to_N ((D0 + 4 * c) mod 4 ^ Z.of_nat (S (S jw)))).
    { assert (E1 : ((D0 + 4 * r) mod 4 ^ Z.of_nat (S (S jw)) = (D0 + 4 * c) mod 4 ^ Z.of_nat (S (S jw)))%Z).
      { pose proof (Z.div_mod r (4 ^ Z.of_nat (S jw)) ltac:(lia)) as D. rewrite Hres in D.
        rewrite EM. set (m := (4 ^ Z.of_nat (S jw))%Z) in *. set (t := (r / m)%Z) in *.
        replace (D0 + 4 * r)%Z with (D0 + 4 * c + t * (4 * m))%Z by (rewrite D; ring).
        apply Z.mod_add. clear - Hm. lia. }
      rewrite <- E1. rewrite Z2N.inj_mod by (first [exact Hd1 | rewrite EM; clear - Hm; lia]).
      f_equal. rewrite Z2N.inj_pow by (clear; lia). f_equal; clear; lia. }
    rewrite EW. exact HW.
Qed.
Theorem mergeG_trail ent p k0 jw s n G (K r c : Z) :
  let q := S p in
  let D0 := (2 * 4 ^ Z.of_nat (S p) - (K + Cw q true) + Z.of_N (6 * LpN p - 6))%Z in
  s <= 2 * LpN q -> 6 <= G -> (Z.of_N (bOf q s) + (6 * Z.of_N (LpN p) - 4 - Z.of_N G) = K - 4 * r)%Z ->
  (3 * Z.of_N s + Z.of_N n = K - 3 * r)%Z ->
  (psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q) < Z.of_N (bOf q s))%Z ->
  (0 <= D0 + 4 * r <= 4 ^ Z.of_nat p)%Z -> (r mod 4 ^ Z.of_nat (S jw) = c)%Z ->
  mwin ent p k0 jw (Z.to_N ((D0 + 4 * c) mod 4 ^ Z.of_nat (S (S jw)))) = true ->
  exists PE rhoE nE, mergeB q s n G (dtsN p) = Some (PE, rhoE, nE) /\ PE = (2 * q + 2)%nat /\
    (3 * Z.of_N rhoE + Z.of_N nE + 3 = (128 * 4 ^ Z.of_nat p + 1) * r + OGc q K true)%Z /\
    (psi (FE PE tE) rhoE = 128 * 4 ^ Z.of_nat p * r + PEc q K true)%Z.
Proof.
  intros q D0 Hs HG6 Hb Hsn Hhb Hband Hres HW.
  pose proof (bOf_psi q s Hs) as EB.
  destruct (rho_range q s Hs ltac:(clear - EB Hhb; lia)) as (Ehb & Hr1 & Hr2).
  destruct (mergeG_res ent p k0 jw s n G K r c) as (PE & rhoE & nE & EM).
  - fold q. rewrite Ehb. exact Hr1.
  - fold q. rewrite Ehb. exact Hr2.
  - exact HG6.
  - exact Hb.
  - fold q. rewrite Ehb. exact Hband.
  - exact Hres.
  - fold q. rewrite Ehb. exact HW.
  - exists PE, rhoE, nE. split; [exact EM|].
    assert (EM' : mergeB q s n G (dtsN (q - 1)) = Some (PE, rhoE, nE)).
    { replace (q - 1)%nat with p by (unfold q; (clear - D0 Hr1 q; lia)). exact EM. }
    assert (Hb' : (Z.of_N (bOf q s) + (6 * Z.of_N (LpN (q - 1)) - 4 - Z.of_N G) = K - 4 * r)%Z).
    { replace (q - 1)%nat with p by (unfold q; (clear - D0 Hr1 q; lia)). exact Hb. }
    destruct (mergeG_bOf q s n G PE rhoE nE K r EM' Hb' Hsn) as (EP & OG & PEe). cbv zeta in OG, PEe.
    fold q in Ehb. rewrite Ehb in OG, PEe. replace (q - 1)%nat with p in OG, PEe by (unfold q; (clear - D0 Hr1 q; lia)).
    split; [exact EP|]. split; [exact OG | exact PEe].
Qed.
