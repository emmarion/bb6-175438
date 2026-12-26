From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3r14_win lin3r20_jumpc lin3s7_blk lin3e15_psi lin3e17_val lin3e17_valb lin3e19_can lin3e22_climb lin3e28_crit lin3e28_cert.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e28_merge lin3e449_win lin3e767_fast.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem variable_win ent p k0 jw s n G (dl : N) :
  let q := S p in
  let hb := LpN q <? s in
  let rho := if hb then s - LpN q - 1 else s - 1 in
  1 <= rho -> rho < LpN q -> 6 <= G ->
  (Ev (blkN q rho) - Z.of_N (G - 2) = Z.of_N (2 * p4 (S p) - dl))%Z ->
  dl <= 6 * p4 p -> mwin ent p k0 jw (dl mod p4 (S (S jw))) = true ->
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
    exact (variable_exE p k0 jw s n G dl Hk0 Hkj Hp' Hsz Hr1 Hr2 HG6 ET Hd4' Hdl E64 (okW_win (T0 + 4) (S p) (S jw) Hjq Hw1 Hc1) Hdx Hwj).
  - rewrite <- Et0 in Hent.
    destruct (crB4_spec _ _ _ Hent) as [Hw1 Hc1]. unfold M in Hw1, Hc1. rewrite <- lin3r20_jumpc.lowW_mod in Hw1, Hc1.
    exact (variable_exG p k0 jw s n G dl Hk0 Hkj Hp' Hsz Hr1 Hr2 HG6 ET Hd4' Hdl (okW_win T0 (S p) (S jw) Hjq Hw1 Hc1) Hdx Hwj).
Qed.
