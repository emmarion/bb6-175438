From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d25_train lin3d31_child lin3d31_death lin3e196_entry lin3e17_any lin3e82_word lin3e107_cfold lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e98_train lin3e107_cons lin3c3_marker lin3e51_wake lin3e50_btrain lin3e93_sweep lin3e197_turn lin3e197_bounds lin3e48_abse lin3e49_te.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition afterI p G := (p4 (S p) - Z.of_nat (gap1 p) + 4*surplus p G + 4)%Z.
Definition afterE p G := (16*absI (afterI p G) (dtsN (p-1))+16)%Z.
Definition wide p := 2*p+1.
Lemma end_raw w G :
 w <> [] -> (G mod 4 = 2)%N -> (1 <= Ew w - Z.of_N G)%Z ->
 exists X k, length X = length w+2 /\
   Ew X = (16 * (Ew w - Z.of_N G) + 16)%Z /\
   forall l n rr, cfgR l n (regU [0] w) ([S0]^^(N.to_nat G) *> Db *> rr) -[tm]->*
     cfgR l (3*k+n) (regP [0] X) (tc t1 *> rr).
Proof.
 intros A B C.
 destruct (lin3e98_train.jumpE [0] ltac:(repeat constructor) tE (or_introl eq_refl) w G A ltac:(lia))
   as (Y & j & L & E & _ & R).
 exists (Y ++ [pb (G mod 4);pD]),j. split; [rewrite length_app; cbn [length]; lia|].
 split; [rewrite Ew_pbD by lia; lia|].
 intros l n r. eapply evstep_trans; [exact (R l n (Db *> r))|].
 pose proof (ident_b [0] Y (G mod 4) l (3*j+n) r ltac:(lia)) as T.
 unfold rg in T. unfold regU. rewrite T. apply evstep_refl.
Qed.
Lemma finish_d p G : permit p G ->
 exists X k, length X = wide p /\ Ew X = afterE p G /\
 forall l r, launch p l (shrink p G) (trainR (dts (p-1)) (DdE *> r)) -[tm]->*
     cfgR l (3*k+2) (regP [0] X) (tc t1 *> r).
Proof.
 intro H. destruct (shrink_info _ _ H) as (M & E & U).
 destruct (W0_facts p ltac:(destruct H;lia)) as (_ & L & N & R & _).
 set (g := N.of_nat (shrink p G)) in *.
 destruct (AnyE_dts (p-1) (Ew (W0 p)-Z.of_N g)%Z g 0%Z M ltac:(lia)
     ltac:(unfold g; lia)) as (HA & HB & HC).
 destruct (abs_anyE [0] ltac:(repeat constructor) (dtsN (p-1)) _ _ N HA)
     as (Y & j & LY & EY & T). rewrite dtsN_length in LY.
 destruct (end_raw Y _ ltac:(intro J; rewrite J in LY; cbn in LY; destruct H; lia) HC ltac:(lia))
     as (X & k & LX & EX & Q).
 exists X,(k+j). split; [unfold wide; destruct H; lia|].
 split; [unfold afterE,afterI; rewrite EX,EY; unfold g; rewrite nat_N_Z,E; reflexivity|].
 intros l r. unfold launch. rewrite R, <- dts_dtsN. unfold g in T. rewrite Nat2N.id in T.
 eapply evstep_trans; [exact (T l 2 (DdE *> r))|].
 replace (3*(k+j)+2) with (3*k+(3*j+2)) by lia. apply Q.
Qed.
Lemma all_train p : dgaps p ++ [6] = dts (S p).
Proof. induction p; [reflexivity|]. cbn [dgaps app]. rewrite IHp. reflexivity. Qed.
Lemma first_train p r : 2 <= p -> trainD (p-1) r =
  mk6 *> [S0]^^(gap1 p) *> trainR (dts (p-1)) r.
Proof.
  intro P. unfold trainD. rewrite all_train. reflexivity.
Qed.
Definition span p G :=
  cl KE [0] (W0 p) + shrink p G + length (trainL (dts (p-1))) + 16.
Lemma finish_span p G X k :
  (forall l r, launch p l (shrink p G) (trainR (dts (p-1)) (DdE *> r)) -[tm]->*
     cfgR l (3*k+2) (regP [0] X) (tc t1 *> r)) ->
  1<=p -> 3*k+2 + cl K1 [0] X = span p G.
Proof.
  intros H P. destruct (W0_facts p P) as (_ & _ & _ & E & _).
  assert (R : forall l r, cfgK KE [0] (W0 p) l 2
    (([S0]^^(shrink p G) ++ trainL (dts (p-1)) ++ DdE) *> r) -[tm]->*
     cfgK K1 [0] X l (3*k+2) ([] *> r)).
  { intros l r. specialize (H l r). unfold launch in H.
    rewrite trainR_L, E in H. rewrite !Str_app_assoc. exact H. }
  pose proof (conserve_K _ _ _ _ _ _ _ _ _ _ R) as C.
  rewrite !length_app, len_p1 in C. change (length DdE) with 14 in C.
  cbn [length] in C. unfold span. lia.
Qed.
Definition out_spec p G X n := length X = wide p /\ Ew X = afterE p G /\
  n + cl K1 [0] X = span p G.
Definition drop_spec p G x :=
  x + 6 + cl KE [0] (W0 p) + shrink p G =
  3*(Lp p-2)+2 + cl KE [1] (W1 p) + (G-upcost p) + 6 + gap1 p.
Theorem child_path p G : permit p G ->
 exists X n, out_spec p G X n /\
 forall l r, exists x, drop_spec p G x /\
  launch p l G (trainD (p-1) (DdE *> r)) -[tm]->+
  cfgR (ls l [2;x]) n (regP [0] X) (tc t1 *> r).
Proof.
  intro H. pose proof (proj1 H) as P.
  destruct (finish_d p G H) as (X & k & L & E & Q).
  exists X, (3*k+2). split; [exact (conj L (conj E (finish_span _ _ _ _ Q ltac:(lia))))|].
  intros l r. rewrite first_train by exact P.
  destruct (one_descent p G H l (trainR (dts (p-1)) (DdE *> r))) as (x & T & D).
  exists x. split; [exact D|]. eapply progress_evstep_trans; [exact T|apply Q].
Qed.
