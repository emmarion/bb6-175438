From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r14_win lin3r20_jumpc lin3s7_blk lin3e19_can lin3e22_climb lin3e28_crit lin3e28_cert.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e28_merge lin3e774_prefix.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition ready p h T :=
 (2<=h)%nat /\ (3*h<=p)%nat /\ 4*N.of_nat (2*p+1)+7<=p4 h /\
 T mod 4=0 /\ okW (lowW T (S p)) /\
 (T/p4 h) mod 4<>3 /\ okW (lowW (4*T) (h+1)).
Lemma first_ready p jw (T0 dm:N) :
 dm<p4 (S (S jw)) -> T0 mod p4 (S (S jw))=p4 (S (S jw))-dm ->
 mwin false p jw jw dm=true -> ready p jw T0.
Proof.
 intros Hdm Mod HW. unfold mwin in HW. cbv zeta in HW.
  set (M := p4 (S (S jw))) in *.
  apply andb_prop in HW as [HW Hwx]. apply andb_prop in HW as [HW Hdx]. apply andb_prop in HW as [HW Hent].
  apply andb_prop in HW as [HW Hd0]. apply andb_prop in HW as [HW Hd4]. apply andb_prop in HW as [HW Hsz].
  apply andb_prop in HW as [HW Hp]. apply andb_prop in HW as [Hk0 Hkj].
  apply Nat.leb_le in Hk0, Hkj, Hp. apply N.leb_le in Hsz. apply N.eqb_eq in Hd4.
  apply negb_true_iff, N.eqb_neq in Hd0, Hdx.
  assert (Et0:T0 mod M=(M-dm) mod M).
  { rewrite Mod,N.mod_small by (clear -Hd0 Hdm;lia). reflexivity. }
  assert (Et:false=true -> (T0+4) mod M=(M+4-dm) mod M).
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
  assert (Hp' : (2 * jw + jw <= p)%nat) by (clear - Hp; lia).
  assert (Hjq : (S jw <= S p)%nat) by (clear - Hp; lia).
 rewrite <- Et0 in Hent.
 destruct (crB4_spec _ _ _ Hent) as [Hw1 Hc1]. unfold M in Hw1,Hc1. rewrite <- lin3r20_jumpc.lowW_mod in Hw1,Hc1.
 assert (D:(3*jw<=p)%nat) by (clear -Hp';lia).
 exact (conj Hk0 (conj D (conj Hsz (conj Hd4' (conj
   (okW_win T0 (S p) (S jw) Hjq Hw1 Hc1) (conj Hdx Hwj)))))).
Qed.
Lemma ready_later p h t n M T x m :
 ready p h x -> (1<=t)%nat -> (h<=n)%nat -> PrefixStage p x t n M T m ->
 T mod 4=0 /\ okW (lowW T M).
Proof.
 intros (H & J & Size & Mod & _ & Dig & W) T0 L C.
 split;[exact (prefix_mod4 p h h x ltac:(lia) ltac:(lia) ltac:(lia) Size Mod Dig _ _ _ _ _ C)|].
 destruct (Nat.lt_ge_cases t h) as [H0|H0].
 - exact (prefix_W p h h 1 x ltac:(lia) ltac:(lia) ltac:(lia) Size Mod Dig W t n M T m C T0 H0).
 - exact (prefix_D p h h x ltac:(lia) ltac:(lia) ltac:(lia) Size Mod Dig t n M T m C H0 L).
Qed.
