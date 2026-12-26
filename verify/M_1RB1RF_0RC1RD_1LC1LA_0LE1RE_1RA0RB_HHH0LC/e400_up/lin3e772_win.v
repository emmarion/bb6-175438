From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3r14_win lin3r20_jumpc lin3s7_blk lin3e15_psi lin3e17_val lin3e17_valb lin3e19_can lin3e22_climb lin3e28_crit lin3e28_cert.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e28_merge lin3e772_fast.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem slope_win ent p k0 jw s n G (T0 dm : N) :
  let q := S p in
  let hb := LpN q <? s in
  let rho := if hb then s - LpN q - 1 else s - 1 in
  1 <= rho -> rho < LpN q -> 6 <= G ->
  (Ev (blkN q rho) - Z.of_N (G - 2) = Z.of_N T0)%Z ->
  8*p4 p<=15*T0 -> T0+4<p4 (S (S p)) ->
  dm<p4 (S (S jw)) -> T0 mod p4 (S (S jw))=p4 (S (S jw))-dm ->
  mwin ent p k0 jw dm=true ->
  exists PE rhoE nE, mergeB q s n G (dtsN p) = Some (PE, rhoE, nE).
Proof.
  intros q hb rho Hr1 Hr2 HG6 ET Floor Top Hdm Mod HW. unfold mwin in HW. cbv zeta in HW.
  set (M := p4 (S (S jw))) in *.
  apply andb_prop in HW as [HW Hwx]. apply andb_prop in HW as [HW Hdx]. apply andb_prop in HW as [HW Hent].
  apply andb_prop in HW as [HW Hd0]. apply andb_prop in HW as [HW Hd4]. apply andb_prop in HW as [HW Hsz].
  apply andb_prop in HW as [HW Hp]. apply andb_prop in HW as [Hk0 Hkj].
  apply Nat.leb_le in Hk0, Hkj, Hp. apply N.leb_le in Hsz. apply N.eqb_eq in Hd4.
  apply negb_true_iff, N.eqb_neq in Hd0, Hdx.
  assert (Et0:T0 mod M=(M-dm) mod M).
  { rewrite Mod,N.mod_small by (clear -Hd0 Hdm;lia). reflexivity. }
  assert (Et:ent=true -> (T0+4) mod M=(M+4-dm) mod M).
  { intros _. rewrite <- N.Div0.add_mod_idemp_l,Mod.
    replace (M-dm+4) with (M+4-dm) by (clear -Hdm;lia). reflexivity. }
  assert (Hd4':T0 mod 4=0).
  { assert (F:(T0 mod M) mod 4=T0 mod 4).
    { unfold M. rewrite pow4_S. apply mod_mod_mul. discriminate. }
    rewrite <-F,Mod. pose proof (N.div_mod dm 4 ltac:(lia)) as A.
    rewrite Hd4,N.add_0_r in A. rewrite A. unfold M. rewrite pow4_S. apply sub_mod4.
    unfold M in Hdm. rewrite pow4_S in Hdm. clear -A Hdm. lia. }
  rewrite <- Et0 in Hdx,Hwx. unfold M in Hdx, Hwx.
  rewrite (digit_mod T0 jw (S (S jw)) ltac:(clear; lia)) in Hdx.
  assert (Hwj : okW (lowW (4 * T0) (jw + 1))).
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
    exact (slope_exE p k0 jw s n G T0 Hk0 Hkj Hp' Hsz Hr1 Hr2 HG6 ET Hd4' Floor Top E64 (okW_win (T0 + 4) (S p) (S jw) Hjq Hw1 Hc1) Hdx Hwj).
  - rewrite <- Et0 in Hent.
    destruct (crB4_spec _ _ _ Hent) as [Hw1 Hc1]. unfold M in Hw1, Hc1. rewrite <- lin3r20_jumpc.lowW_mod in Hw1, Hc1.
    exact (slope_exG p k0 jw s n G T0 Hk0 Hkj Hp' Hsz Hr1 Hr2 HG6 ET Hd4' Floor Top (okW_win T0 (S p) (S jw) Hjq Hw1 Hc1) Hdx Hwj).
Qed.
