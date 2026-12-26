From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3r14_win lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_val lin3e17_valb lin3e19_can lin3e22_climb lin3e27_merge lin3e28_crit lin3e28_cert.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e28_merge lin3e449_fast.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma wide_mods M a dl : M <> 0 -> dl <= 6 * a * M -> 1 <= dl mod M ->
  (6 * a * M - dl) mod M = (M - dl mod M) mod M /\ (8 * a * M - dl) mod M = (M - dl mod M) mod M /\
  (4 <= M -> (8 * a * M - dl + 4) mod M = (M + 4 - dl mod M) mod M).
Proof.
  intros HM Hdl H1. pose proof (N.div_mod dl M HM) as DM. pose proof (N.mod_lt dl M HM) as Hdm.
  set (dm := dl mod M) in *. set (b := dl / M) in *. clearbody dm b.
  assert (E : dl = b * M + dm) by lia. clear DM. subst dl.
  assert (Hle8 : b * M + dm <= 8 * a * M) by nia.
  split; [|split].
  - replace (6 * a * M - (b * M + dm)) with (6 * a * M - (b * M + dm) + 0) by lia.
    rewrite (mod_shift (6*a) b M dm 0 HM Hdm ltac:(lia) Hdl H1). f_equal; lia.
  - replace (8 * a * M - (b * M + dm)) with (8 * a * M - (b * M + dm) + 0) by lia.
    rewrite (mod_shift (8 * a) b M dm 0 HM Hdm ltac:(lia) Hle8 H1). f_equal; lia.
  - intro H4. exact (mod_shift (8 * a) b M dm 4 HM Hdm H4 Hle8 H1).
Qed.
Theorem wide_win ent p k0 jw s n (dl : N) :
  let q := S p in
  let hb := LpN q <? s in
  let rho := if hb then s - LpN q - 1 else s - 1 in
  1 <= rho -> rho < LpN q ->
  (Ev (blkN q rho) - Z.of_N (6 * LpN p - 6) = Z.of_N (2 * p4 (S p) - dl))%Z ->
  dl <= 6 * p4 p -> mwin ent p k0 jw (dl mod p4 (S (S jw))) = true ->
  exists PE rhoE nE, mergeB q s n (6 * LpN p - 4) (dtsN p) = Some (PE, rhoE, nE).
Proof.
  intros q hb rho Hr1 Hr2 ET Hdl HW. unfold mwin in HW. cbv zeta in HW.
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
  set (T0 := 2 * p4 (S p) - dl). set (x := 6 * p4 p - dl).
  assert (H1dm : 1 <= dm) by (revert Hd0; generalize dm; clear; intros; lia).
  assert (Hdl' : dl <= 6 * a * M) by (rewrite <-N.mul_assoc, <- Ea; exact Hdl).
  assert (HM4 : 4 <= M).
  { unfold M. rewrite (pow4_S (S jw)). pose proof (p4_pos (S jw)) as Hq. revert Hq. generalize (p4 (S jw)). clear. intros. lia. }
  destruct (wide_mods M a dl HM Hdl' H1dm) as (Ex0 & Et00 & Et4). specialize (Et4 HM4). fold dm in Ex0, Et00, Et4.
  assert (E8 : 2 * p4 (S p) = 8 * a * M).
  { rewrite (pow4_S p), Ea. ring. }
  assert (Ex : x mod M = (M - dm) mod M) by (unfold x; rewrite Ea,N.mul_assoc; exact Ex0).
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
    exact (wide_exE p k0 jw s n dl Hk0 Hkj Hp' Hsz Hr1 Hr2 ET Hd4' Hdl E64 (okW_win (T0 + 4) (S p) (S jw) Hjq Hw1 Hc1) Hdx Hwj).
  - rewrite <- Et0 in Hent.
    destruct (crB4_spec _ _ _ Hent) as [Hw1 Hc1]. unfold M in Hw1, Hc1. rewrite <- lin3r20_jumpc.lowW_mod in Hw1, Hc1.
    exact (wide_exG p k0 jw s n dl Hk0 Hkj Hp' Hsz Hr1 Hr2 ET Hd4' Hdl (okW_win T0 (S p) (S jw) Hjq Hw1 Hc1) Hdx Hwj).
Qed.
Theorem wide_res ent p k0 jw s n (K r c : Z) :
  let q := S p in
  let hb := LpN q <? s in
  let rho := if hb then s - LpN q - 1 else s - 1 in
  let D0 := (2 * 4 ^ Z.of_nat (S p) - (K + Cw q hb) + Z.of_N (6 * LpN p - 6))%Z in
  1 <= rho -> rho < LpN q -> Z.of_N (bOf q s) = (K - 4 * r)%Z ->
  (0 <= D0 + 4 * r <= 6 * 4 ^ Z.of_nat p)%Z -> (r mod 4 ^ Z.of_nat (S jw) = c)%Z ->
  mwin ent p k0 jw (Z.to_N ((D0 + 4 * c) mod 4 ^ Z.of_nat (S (S jw)))) = true ->
  exists PE rhoE nE, mergeB q s n (6 * LpN p - 4) (dtsN p) = Some (PE, rhoE, nE).
Proof.
  intros q hb rho D0 Hr1 Hr2 Hb [Hd1 Hd2] Hres HW.
  pose proof (entry_Ev q s K r Hr1 Hr2 Hb) as EE. fold hb rho in EE.
  assert (EpN : Z.of_N (p4 p) = (4 ^ Z.of_nat p)%Z) by (rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  assert (EpN1 : Z.of_N (p4 (S p)) = (4 ^ Z.of_nat (S p))%Z) by (rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  assert (Hpz : (0 < 4 ^ Z.of_nat p)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (Epz : (4 ^ Z.of_nat (S p) = 4 * 4 ^ Z.of_nat p)%Z) by (rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; reflexivity).
  apply (wide_win ent p k0 jw s n (Z.to_N (D0 + 4 * r)) Hr1 Hr2).
  - assert (G : (Ev (blkN q rho) - Z.of_N (6 * LpN p - 6) = Z.of_N (2 * p4 (S p) - Z.to_N (D0 + 4 * r)))%Z).
    { rewrite EE. revert Hd1 Hd2 Hpz Epz EpN EpN1. unfold D0.
      generalize (Cw q hb), (4 ^ Z.of_nat p)%Z, (4 ^ Z.of_nat (S p))%Z, (p4 p), (p4 (S p)), (6 * LpN p - 6).
      clear. intros. lia. }
    exact G.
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
